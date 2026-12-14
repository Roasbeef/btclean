import BtcLean.Impl.ISA.RV64.VerifyReaderFrame

/-!
  # Locking inputs after the RV64 token reader returns

  The reader may leave arbitrary bytes in its 112-byte frame.
  Executable mappings are disjoint by permission. The remaining
  data reads use the same separation as the subsequent calls.

  Checked claims:
  * Live code cannot overlap the numeric serializer's writable frame.
  * The verifier, interpreter, script object and script bytes
    survive reuse of the private frame.
  * Numeric allocation and witness inspection retain their entry
    conditions without assumptions about the reader's final bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

variable {m heap : Memory} {p : Permissions} {r : Nat → Word}
  {bias fn sp low guard canary err data stop obj base a : Word} {n k : Nat}
  {live remaining : Word → Prop} {flags : BtcLean.Script.Flags}
  {witness : List (List UInt8)} {bytes : List UInt8}

private theorem codeApart {dst : Word} (write : Span p.writable dst k)
    (ex : TextAccess p a n) : DisjointRead dst k a n := by
  intro j hj
  by_contra! h
  have bad := write.2 _ h
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm dst,
    BitVec.sub_add_cancel] at bad
  exact p.protectedCode _ (ex.2.2 j hj) bad

/-- Live executable bytes outside the verifier outputs are also
protected from the numeric serializer's writable frame. -/
theorem Protected.ofText (write : Span p.writable low 144)
    (ex : TextAccess p a n) (span : Span live a n) (safe : Outside sp err a n) :
    Protected live sp low err a n :=
  ⟨span, codeApart write ex, safe⟩

/-- The resolved stub and verifier text survive writes in the
reader frame when the import slot is outside that frame. -/
theorem Loaded.reader (h : Loaded p m bias sp err fn)
    (write : Span p.writable (child sp + -112) 112)
    (slot : DisjointRead (child sp + -112) 112 (bias + coreRV64MemsetSlot) 8)
    (keep : Scan.Framed m heap (child sp + -112) 112) : Loaded p heap bias sp err fn := by
  obtain ⟨code, ex, safe, lib⟩ := h
  exact ⟨keep.mapped (codeApart write ex) code, ex, safe,
    { lib with text := keep.mapped (codeApart write lib.exec) lib.text
               resolved := (keep _ _ slot).trans lib.resolved }⟩

/-- The interpreter stays initialized with its guard intact after
the reader writes its private frame. -/
theorem Environment.reader (h : Environment p m base sp err guard canary)
    (rd : Eval.Reader p m base (child sp) guard data n) (safe : StaticSafe base sp)
    (keep : Scan.Framed m heap (child sp + -112) 112) :
    Environment p heap base sp err guard canary := by
  have init {off : Word} (member : off ∈ ([0x6c8178, 0x6c8188, 0x6c8198, 0x6c81a0] : List Word))
      (old : Eval.Initialized p m (child sp) (base + off)) :
      Eval.Initialized p heap (child sp) (base + off) :=
    ⟨old.1, old.2.1, fun eq => old.2.2 ((keep _ _ (safe _ member)).symm.trans eq)⟩
  refine ⟨?_, h.text, h.helper, h.statics,
    ⟨h.ptr.1, (keep _ _ rd.cell.2.2).trans h.ptr.2.1, h.ptr.2.2⟩,
    ⟨h.value.1, (keep _ _ rd.key.2.1).trans h.value.2.1, h.value.2.2⟩, h.status⟩
  exact ⟨keep.mapped (codeApart rd.write h.warm.exec) h.warm.text, h.warm.exec, h.warm.safe,
    keep.mapped (codeApart rd.write h.warm.guardEx) h.warm.guard, h.warm.guardEx,
    h.warm.guardSafe, init (by decide) h.warm.zero, init (by decide) h.warm.one,
    init (by decide) h.warm.no, init (by decide) h.warm.yes⟩

/-- The locking script object and contents survive the earlier
reader when its object is disjoint from the private frame. -/
theorem Locking.readerFrame (pk : Locking p m base sp err guard obj data stop bytes)
    (apart : DisjointRead (child sp + -112) 112 obj 32)
    (keep : Scan.Framed m heap (child sp + -112) 112) :
    Locking p heap base sp err guard obj data stop bytes := by
  refine ⟨?_, ⟨pk.view.span, pk.view.bound, ?_⟩, pk.size, pk.ptr,
    pk.object, pk.script, ?_, pk.text⟩
  · have ptr : readLE heap obj 8 = readLE m obj 8 := by
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
        keep _ _ (apart.field 0 8 (by decide))
    unfold Storage
    erw [ptr, keep _ _ (apart.field 28 4 (by decide))]
    exact pk.storage
  · exact fun i hi => (keep.byte pk.reader.script.1 hi).trans (pk.view.contents i hi)
  · exact { pk.reader with
      code := keep.mapped pk.reader.safe.1 pk.reader.code
      cell := ⟨pk.reader.cell.1, (keep _ _ pk.reader.cell.2.2).trans pk.reader.cell.2.1,
        pk.reader.cell.2.2⟩ }

private theorem keepText {image : Array (BitVec 8)}
    (h : LoadedText p live m sp err a image)
    (write : Span p.writable (child sp + -112) 112)
    (keep : Scan.Framed m heap (child sp + -112) 112) :
    LoadedText p live heap sp err a image :=
  ⟨keep.mapped (codeApart write h.2.1) h.1, h.2⟩

/-- Only the witness cursors and executable symbols in the
verifier suffix depend on the incoming memory. All of them
lie outside the reader frame. -/
theorem Suffix.reader (h : Suffix p live remaining m bias sp low guard r flags witness)
    (top : child sp = low + 144) (write : Span p.writable (child sp + -112) 112)
    (keep : Scan.Framed m heap (child sp + -112) 112) :
    Suffix p live remaining heap bias sp low guard r flags witness := by
  refine { h with p2sh := keepText h.p2sh write keep
                  program := keepText h.program write keep
                  release := keepText h.release write keep
                  vector := ?_ }
  intro enabled
  obtain ⟨safe, view⟩ := h.vector enabled
  have apart := safe.reader top
  have head : DisjointRead (child sp + -112) 112 (selected bias r) 8 := by
    simpa using apart.field 0 8 (by decide)
  refine ⟨safe, view.1, view.2.1, ?_⟩
  erw [keep _ _ head, keep _ _ (apart.field 8 8 (by decide))]
  exact view.2.2

private theorem keepImage {image : Array (BitVec 8)}
    (old : Heap.Image live low k m a image) (keep : Scan.Framed m heap low k) :
    Heap.Image live low k heap a image :=
  ⟨old.span, old.apart, keep.mapped old.apart old.mapped⟩

/-- The numeric serializer reserves the reader's whole frame
and the insertion helper uses exactly those 112 bytes. Their
entry conditions allow arbitrary previous contents there. -/
theorem Numeric.reader (h : Numeric p live m base sp low guard canary r n)
    (keep : Scan.Framed m heap (child sp + -112) 112) :
    Numeric p live heap base sp low guard canary r n := by
  have top : child sp = low + 144 := h.number.stack
  have upper : Scan.Framed m heap (low + 32) 112 := by
    rw [top, BitVec.add_assoc] at keep
    exact keep
  have full : Scan.Framed m heap low 144 :=
    fun a n safe => upper a n (safe.storeField 32 112 (by decide))
  refine { h with table := keep.mapped h.readerSafe h.table
                  number := ?_
                  move := ?_ }
  · have x := h.number
    exact { x with
      code := keepImage x.code full
      alloc := keepImage x.alloc full
      cell := ⟨x.cell.1, (full _ _ x.cell.2.2).trans x.cell.2.1, x.cell.2.2⟩
      key := ⟨x.key.1, x.key.2.1, (full _ _ x.key.2.2.2.1).trans x.key.2.2.1, x.key.2.2.2⟩ }
  · have x := h.move
    exact { x with
      code := keepImage x.code upper
      alloc := keepImage x.alloc upper
      cell := ⟨x.cell.1, (upper _ _ x.cell.2.2).trans x.cell.2.1, x.cell.2.2⟩
      inv := ⟨upper.mapped x.inv.2.2 x.inv.1, x.inv.2⟩
      maximum := ⟨upper.mapped x.maximum.2.2 x.maximum.1, x.maximum.2⟩
      key := ⟨x.key.1, x.key.2.1, (upper _ _ x.key.2.2.2.1).trans x.key.2.2.1, x.key.2.2.2⟩ }

end BtcLean.Impl.ISA.RV64.Verify
