import BtcLean.Impl.ISA.RV64.ScriptHashLocked

/-!
  # Step goes from the unlocking script to the locking script on RV64

  Checked claims:
  * With the P2SH marker set, every run from the end of the unlocking script
    saves the stack and reaches the first opcode of the locking script.
  * The premises of the loop hold again, and the saved headers are now a fixed
    input.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.SavedStack
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {a : StackArea} {post : State → Prop}
  {I J : Word → Prop} {m heap : Memory} {r : Nat → Word} {b o : Word}
  {old g vm pair main ra data cap : Word} {bytes : List UInt8} {depth d n k cost : Nat}

/-- An address as an offset of its object. -/
theorem inner_at (x : Word) : o + word (x - o).toNat = x := by
  rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- A byte of one object lies outside a separate one. -/
theorem inner_apart {x : Word} (gap : DisjointRead b n o k) (mem : Inner o k x) :
    n ≤ (x - b).toNat := by
  have := gap _ mem
  rwa [show o + BitVec.ofNat 64 (x - o).toNat = x from inner_at x] at this

/-- An object is separate from more inputs. -/
theorem more_inputs (own : GoOwned p H a I b n m) (gap : DisjointRead b n o k) :
    GoOwned p H a (fun x => I x ∨ Inner o k x) b n m :=
  { own with apart := fun x mem => mem.elim (own.apart x) (inner_apart gap) }

/-- Writes to an object of the routine cost nothing. -/
theorem wrote_grown (f : GoFrame p H a g I m m) (own : GoOwned p H a I o k m)
    (writes : Framed m heap o k) : H.Grown 0 m heap := by
  refine (f.quiet (fun x mine => ?_) fun x mem => ?_).2
  · exact byte_of_read (writes x 1 (at_byte (own.records mine)))
  · exact byte_of_read (writes x 1 (at_byte (own.apart x mem)))

/-- A script stays the same script while the inputs do. -/
theorem _root_.BtcLean.Impl.ISA.RV64.NewEngine.ParseInput.rebase
    (h : ParseInput p I m old g data cap bytes) (same : ∀ x, I x → heap x = m x)
    (wide : ∀ x, I x → J x) : ParseInput p J heap old g data cap bytes :=
  { h with
    backing := h.backing.mono wide
    contents := fun i hi => (same _ (h.backing.2 i hi)).trans (h.contents i hi) }

/-- A step below the frame that also uses the argument space is a step of the
whole area. -/
theorem _root_.BtcLean.Impl.ISA.StackArea.Step.widen {low : Nat}
    (h : StackArea.Step H ⟨a.sp, a.depth, low⟩ cost m heap) (held : StackArea.Held p H a)
    (fits : low ≤ a.top) : StackArea.Step H a cost m heap := by
  have same : a.callee 0 a.depth low = ⟨a.sp, a.depth, low⟩ :=
    congrArg (fun b => (⟨b, a.depth, low⟩ : StackArea)) (BitVec.sub_zero _)
  rw [← same] at h
  exact h.caller held (by omega) (by omega)

/-- The writes between the two scripts spare all other fields of the engine. -/
theorem saved_fields {u out : Memory} {q x y : Word} (same : readLE u (vm + word n) k =
      readLE (saving m vm) (vm + word n) k)
    (eq : out = storeLE 8 (saveSlice u vm q x y) (vm + 168) 0) (fits : n + k ≤ 440)
    (far : n + k ≤ 152 ∨ 176 ≤ n ∧ n + k ≤ 264 ∨ 288 ≤ n) (count : n + k ≤ 376 ∨ 384 ≤ n) :
    readLE out (vm + word n) k = readLE m (vm + word n) k := by
  have away (o : Word) (gap : o.toNat + 8 ≤ n ∨ n + k ≤ o.toNat) (low : o.toNat ≤ 432) :
      DisjointRead (vm + o) 8 (vm + word n) k := by
    refine DisjointRead.atOffsets _ fun j => ?_
    have := j.isLt
    simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have num : (168 : Word).toNat = 168 ∧ (264 : Word).toNat = 264 ∧ (272 : Word).toNat = 272 ∧
      (280 : Word).toNat = 280 ∧ (152 : Word).toNat = 152 ∧ (160 : Word).toNat = 160 ∧
      (376 : Word).toNat = 376 := by decide
  rw [eq, saveSlice, (away 168 (by omega) (by omega)).read_store,
    (away 264 (by omega) (by omega)).read_store, (away 280 (by omega) (by omega)).read_store,
    (away 272 (by omega) (by omega)).read_store, same, saving, resetCounters,
    (away 152 (by omega) (by omega)).read_store, (away 160 (by omega) (by omega)).read_store,
    (away 376 (by omega) (by omega)).read_store]

/-- Every run saves the stack of the unlocking script and reaches the first
opcode of the locking script. -/
theorem lockRun (alloc : MakesTables p lib H) (w : World p H I m old g vm pair main depth)
    (tools : Tools p I m) (script : ParseInput p I m old g data cap bytes)
    (nonempty : bytes ≠ []) (short : bytes.length ≤ 10000)
    (aligned : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (list : Span I pair 48 ∧ Span p.readable pair 48 ∧ pair.toNat % 8 = 0)
    (entry : SliceAt m (pair + 24) data (word bytes.length) cap)
    (first : readLE m (vm + 128) 8 = pair) (fields : PushFields m vm 0)
    (marked : readLE m (vm + 82) 1 = 1) (version : readLE m (vm + 80) 2 = 0)
    (header : SliceAt m (vm + 288) main (word d) 1003) (few : d ≤ 1003)
    (tokenizer : readLE m (base old + 248) 8 = vm + 176)
    (calls : SavedCalls m (base old) vm ra)
    (top : r 2 = base old) (thread : r 27 = g) (room : H.charge (24 * d) ≤ H.room m)
    (next : ∀ u q heap, Locked p H I m heap old g vm pair main ra data cap q bytes depth d u →
      Served p lib post u) :
    Served p lib post ⟨btcdRV64EngineStepBase + 292, r, m⟩ := by
  obtain ⟨index, count, f424, f360, f312, f328⟩ := fields
  obtain ⟨c0, c256, c264, c280, c288⟩ := calls
  have f0 := w.frame.fix w.items
  have own0 := more_inputs w.engine apart.flip
  have main0 (off k : Nat) (fits : off + k ≤ 24 * 1003) :
      Span (fun x => I x ∨ Inner main (24 * 1003) x) (main + word off) k :=
    inner w.items.read.1 fits
  have tools0 : Tools p (fun x => I x ∨ Inner main (24 * 1003) x) m :=
    tools.after w.frame fun _ => Or.inl
  have deep : 40 ≤ depth := le_trans (by decide) w.deep
  have stack : readLE m (vm + 288) 8 = main ∧ readLE m (vm + 296) 8 = word d :=
    by
    have h := header
    simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at h
    exact ⟨h.1, h.2.1⟩
  have source : Span (fun x => I x ∨ Inner main (24 * 1003) x) main (24 * d) ∧
      Span p.readable main (24 * d) ∧ main.toNat % 8 = 0 :=
    ⟨by simpa [word] using main0 0 (24 * d) (by omega), front w.items.read (by omega), aligned.2⟩
  have filled : word bytes.length ≠ 0 := fun zero => nonempty (List.length_eq_zero_iff.mp (by
    have h := congrArg BitVec.toNat zero
    rw [word, BitVec.toNat_ofNat] at h
    change bytes.length % 2 ^ 64 = 0 at h
    omega))
  have few' : d < 2 ^ 31 := by omega
  have list0 : Span (fun x => I x ∨ Inner main (24 * 1003) x) pair 48 ∧
      Span p.readable pair 48 ∧ pair.toNat % 8 = 0 := ⟨list.1.mono fun _ => .inl, list.2⟩
  refine saveRun alloc f0 own0 aligned.1 deep (show 296 ≤ 392 by decide) tools0.step tools0.get
    tools0.makeJump tools0.make tools0.desc tools0.barrier top thread c264 index marked version
    stack
    few' source ⟨first, count⟩ list0 entry filled room fun t u q load got mem => ?_
  obtain ⟨pc, r1, m1⟩ := t
  dsimp only at mem
  have writes0 : Framed m (saving m vm) vm 440 := Framed.write (by decide)
    (Framed.write (by decide) (Framed.write (by decide) fun _ _ _ => rfl))
  obtain ⟨f1, own1⟩ := f0.wrote own0 writes0
  have g1 := (w.frame.wrote w.engine writes0).1
  have both := f1.rebase.fix own1
  have step := StackArea.Step.widen (a := ⟨base old, depth, 392⟩) got.step
    f0.held (show 16 ≤ 392 by decide)
  have f2 := GoFrame.stepped both step
  have own2 := own1.after step.grown
  have writes1 : Framed u m1 vm 440 := by
    rw [mem]
    exact Framed.write (by decide) (Framed.write (by decide) (Framed.write (by decide)
      (Framed.write (by decide) fun _ _ _ => rfl)))
  obtain ⟨f3, own3⟩ := (GoFrame.stepped f1 step).wrote own2 writes1
  have frame := ((GoFrame.stepped g1 step).wrote
    { own2 with apart := fun x mem => own2.apart x (.inl mem) } writes1).1
  have grown0 := wrote_grown f0 own0 writes0
  have grown1 := wrote_grown (GoFrame.stepped f1 step).rebase own2 writes1
  have grown : H.Grown (H.charge (24 * d)) m m1 := by
    simpa using (grown0.trans step.grown).trans grown1
  have engine (off k : Nat) (fits : off + k ≤ 440) :
      readLE u (vm + word off) k = readLE (saving m vm) (vm + word off) k :=
    f2.read (inner own1.read.1 fits)
  have field (off k : Nat) (fits : off + k ≤ 440)
      (far : off + k ≤ 152 ∨ 176 ≤ off ∧ off + k ≤ 264 ∨ 288 ≤ off)
      (count : off + k ≤ 376 ∨ 384 ≤ off) :
      readLE m1 (vm + word off) k = readLE m (vm + word off) k :=
    saved_fields (engine off k fits) mem fits far count
  have mainRead (off k : Nat) (fits : off + k ≤ 24 * 1003) :
      readLE m1 (main + word off) k = readLE m (main + word off) k := f3.read (main0 off k fits)
  have script1 : ParseInput p I m1 old g data cap bytes := script.rebase frame.same fun _ => id
  have w1 := w.after frame grown script
  have new : GoOwned p H ⟨base old, depth, 392⟩ I q (24 * d) m1 :=
    .fresh g1 got.read.1 got.write got.fresh fun i hi => grown1.live _ (got.live i hi)
  have engineGap : DisjointRead vm 440 q (24 * d) := (own1.miss got.fresh).flip
  have mainGap : DisjointRead main (24 * 1003) q (24 * d) :=
    ((w.items.after grown0).miss got.fresh).flip
  have w2 := w1.protect (J := Inner q (24 * d)) (fun x mem => inner_at (o := q) x ▸ new.off.2 _ mem)
    (fun x mem => inner_at (o := q) x ▸ new.safe.2 _ mem) (fun x mem => inner_apart engineGap mem)
    (fun x mem => inner_apart mainGap mem) script1
  have script2 : ParseInput p (fun x => I x ∨ Inner q (24 * d) x) m1 old g data cap bytes :=
    script.rebase frame.same fun _ => Or.inl
  have script3 : ParseInput p (fun x => (I x ∨ Inner q (24 * d) x) ∨ H.records x) m1 old g data cap
      bytes := script.rebase frame.same fun _ mem => .inl (.inl mem)
  have local_ (off : Nat) (low : 16 ≤ off) (fits : off + 8 ≤ 296) :
      readLE m1 (base old + word off) 8 = readLE m (base old + word off) 8 :=
    (writes1 _ _ (own3.frame f3 (off := off) (l := 8) (by dsimp only; omega)).flip).trans
      ((frameKept (a := ⟨base old, depth, 392⟩) f1.rebase got.step low (by dsimp only; omega)).trans
        (writes0 _ _ (own0.frame f0 (off := off) (l := 8) (by dsimp only; omega)).flip))
  have linkWord : readLE m1 (base old + 0) 8 = readLE m (base old + 0) 8 := by
    have a := writes1 _ _ (own3.frame f3 (off := 0) (l := 8) (show 0 + 8 ≤ 392 by decide)).flip
    have c := writes0 _ _ (own0.frame f0 (off := 0) (l := 8) (show 0 + 8 ≤ 392 by decide)).flip
    have b := got.link
    dsimp only at a b c
    simp only [word, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at a b c ⊢
    exact a.trans (b.trans c)
  have word152 : readLE m1 (vm + 152) 8 = 1 := by
    have h := engine 152 8 (by decide)
    rw [mem]
    simp (disch := decide) only [saveSlice, saving, resetCounters, DisjointRead.read_field, word,
      Scan.read_eight, BitVec.ofNat_eq_ofNat] at h ⊢
    exact h
  have word160 : readLE m1 (vm + 160) 8 = 0 := by
    have h := engine 160 8 (by decide)
    rw [mem]
    simp (disch := decide) only [saveSlice, saving, resetCounters, DisjointRead.read_field, word,
      Scan.read_eight, BitVec.ofNat_eq_ofNat] at h ⊢
    exact h
  have word376 : readLE m1 (vm + 376) 8 = 0 := by
    have h := engine 376 8 (by decide)
    rw [mem]
    simp (disch := decide) only [saveSlice, saving, resetCounters, DisjointRead.read_field, word,
      Scan.read_eight, BitVec.ofNat_eq_ofNat] at h ⊢
    exact h
  have slice : readLE m1 (vm + 264) 8 = q ∧ readLE m1 (vm + 272) 8 = word d ∧
      readLE m1 (vm + 280) 8 = word d := by
    rw [mem]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [saveSlice, DisjointRead.read_field, Scan.read_eight]
  have fields1 : PushFields m1 vm 1 :=
    ⟨word152, (field 136 8 (by decide) (by decide) (by decide)).trans count,
      (field 424 8 (by decide) (by decide) (by decide)).trans f424,
      (field 360 8 (by decide) (by decide) (by decide)).trans f360,
      (field 312 1 (by decide) (by decide) (by decide)).trans f312,
      (field 328 8 (by decide) (by decide) (by decide)).trans f328⟩
  have header1 : SliceAt m1 (vm + 288) main (word d) 1003 := by
    simp only [SliceAt, BitVec.add_assoc] at header ⊢
    exact ⟨(field 288 8 (by decide) (by decide) (by decide)).trans header.1,
      (field 296 8 (by decide) (by decide) (by decide)).trans header.2.1,
      (field 304 8 (by decide) (by decide) (by decide)).trans header.2.2⟩
  have calls1 : SavedCalls m1 (base old) vm ra :=
    ⟨linkWord.trans c0, (local_ 256 (by decide) (by decide)).trans c256,
      (local_ 264 (by decide) (by decide)).trans c264,
      (local_ 280 (by decide) (by decide)).trans c280,
      (local_ 288 (by decide) (by decide)).trans c288⟩
  have token1 := (local_ 248 (by decide) (by decide)).trans tokenizer
  refine Served.block (installRun (w2.wide script2) script3 load rfl token1 calls1 fields1 header1
    word160 word376 few) ?_
  rintro s ⟨ready, -, prior, -, -, -, keep⟩
  refine next s q m1 ⟨w2, ready, grown, frame, got.read, fun j lt x mem' => ?_,
    ⟨(keep 264 8 (by decide) (by decide)).trans slice.1,
      (keep 272 8 (by decide) (by decide)).trans slice.2.1,
      (keep 280 8 (by decide) (by decide)).trans slice.2.2⟩,
    fun off k fits far count => ?_, fun i hi off fits => ?_⟩
  · obtain ⟨fits, -, eq⟩ := small_x mem'
    have e (b : Word) : b + word (24 * j) + x = b + word (24 * j + x.toNat) := by
      conv_lhs => rw [eq]
      rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    have h := got.copied j lt x mem'
    rw [e, e] at h ⊢
    have out := writes1 _ _ (engineGap.field (24 * j + x.toNat) 8 (by omega))
    have back := writes0 _ _ (apart.flip.field (24 * j + x.toNat) 8 (by omega))
    exact out.trans (h.trans back)
  · exact (keep off k fits (by omega)).trans (field off k fits (by omega) count)
  refine (prior i hi off fits).trans ?_
  have e : StackPush.slot main i + off = main + word (24 * i + off.toNat) := by
    simp only [StackPush.slot, word, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.add_assoc]
  rw [e]
  exact mainRead _ _ (by omega)

end BtcLean.Impl.ISA.RV64.ScriptHash
