import BtcLean.Impl.ISA.X86.ParseEntry
import BtcLean.Impl.ISA.X86.NextAccess
import BtcLean.Impl.ISA.X86.EvalLoop

/-!
  # Returning from the x86-64 parser at normal exhaustion

  Next returns zero at exhaustion. The parser returns the two
  words of the error interface and restores its caller's frame.

  Checked claims:
  * With no error the parser restores the caller's state and returns nil.
  * An empty script reaches both RET instructions with checked accesses.
  * The caller's link and reads outside both frames survive.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead Apart read_after_spill)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (Stopped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp ra bp fs : Word} {f : Flags}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- The parser returns a nil error through the saved link, restoring
the caller's frame pointer, goroutine, segment base and zero XMM15. -/
def Success (sp ra bp g fs : Word) (t : State) : Prop :=
  t.pc = ra ∧ t.regs 4 = sp + 240 ∧ t.regs 5 = bp ∧ t.regs 14 = g ∧ t.fsBase = fs ∧
  t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = 0 ∧ t.regs 3 = 0

/-- A false Next result and nil error words lead to a nil return
through the caller's link. -/
theorem finish (mapped : Mapped btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses m)
    (ex : UserSpan p.executable btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses.size)
    (read : UserSpan p.readable sp 256)
    (stack : r 4 = sp + 8) (done : r 0 = 0) (lo : r 46 = 0) (hi : r 47 = 0)
    (saved : readLE m (sp + 224) 8 = bp)
    (link : readLE m (sp + 232) 8 = ra) (canonical : ra.toNat < 2 ^ 47)
    (itab : readLE m (sp + 184) 8 = 0) (data : readLE m (sp + 192) 8 = 0) :
    RunToRet (some p) ⟨btcdAMD64CheckScriptParsesBase + 328, r, f, m, fs⟩
      (fun t => Success sp ra bp (r 14) fs t ∧ t.mem = m) := by
  have exec : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64CheckScriptParsesBase
        btcdAMD64CheckScriptParses.size) :=
    Need.some.mpr ex
  x86_block mapped
  rw [done, ite_eq_right (by decide)]
  x86_block mapped
  simp only [stack, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  iterate 4 refine ⟨Spend.xSlot read (by decide), ?_⟩
  have target : (readLE m (sp + 232) 8).toNat < 2 ^ 47 := by rwa [link]
  exact ⟨target, link, rfl, saved, rfl, rfl, lo, hi, itab, data⟩

/-- The two executable functions, parser frame and eight-byte spill
used at normal exhaustion. -/
structure Layout (p : Permissions) (sp : Word) : Prop where
  /-- All parser bytes are executable. -/
  parser : UserSpan p.executable btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses.size
  /-- The frame and spill area miss the parser code. -/
  separate : DisjointRead sp 256 btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses.size
  /-- The parser may read its local and argument slots. -/
  read : UserSpan p.readable sp 256
  /-- The parser may write its local and argument slots. -/
  write : UserSpan p.writable sp 256
  /-- The nested tokenizer code is executable. -/
  next : UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size
  /-- The nested BP spill misses the tokenizer code. -/
  away : Apart (sp - 8) btcdAMD64NextBase btcdAMD64Next.size
  /-- The nested call can save the frame pointer. -/
  spill : UserSpan p.writable (sp - 8) 8
  /-- The nested return can read the frame pointer. -/
  reload : UserSpan p.readable (sp - 8) 8

/-- The spill eight bytes below the parser frame cannot touch any of its slots. -/
theorem below (sp : Word) : Apart (sp - 8) sp 256 := by
  have apart : Apart (sp - 8 + 0#64) (sp - 8 + 8) 256 :=
    DisjointRead.atOffsets _ (by decide)
  rw [BitVec.add_zero, BitVec.sub_add_cancel] at apart
  exact apart

/-- The parser's receiver and nested spill meet the entry permissions of Next. -/
theorem Layout.entry (layout : Layout p sp)
    (stack : r 4 = sp) (tok : r 0 = sp + 112)
    (guard : UserSpan p.readable (r 14 + 16) 8) :
    Next.EntryAccess p r := by
  refine ⟨layout.next, guard, by rw [stack]; exact layout.spill,
    by rw [stack]; exact layout.reload, ?_, ?_⟩
  · rw [stack]
    simpa using layout.read.field 0 8 (by decide)
  · rw [tok]
    exact layout.read.field 112 88 (by decide)

/-- The only write on a stopped Next call is its saved frame pointer. -/
def stoppedMemory (m : Memory) (sp : Word) : Memory :=
  store64 m (sp - 8) (sp + 224)

/-- At normal exhaustion Next returns false and the parser returns nil
to its original caller. Both functions retire their return instructions. -/
theorem exhausted (layout : Layout p sp)
    (parser : Mapped btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses m)
    (next : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : r 4 = sp) (tok : r 0 = sp + 112) (base : r 5 = sp + 224)
    (lo : r 46 = 0) (hi : r 47 = 0)
    (link : readLE m sp 8 = btcdAMD64CheckScriptParsesBase + 328)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < sp.toNat)
    (stop : Stopped m (sp + 112))
    (itab : readLE m (sp + 184) 8 = 0) (data : readLE m (sp + 192) 8 = 0)
    (bpSlot : readLE m (sp + 224) 8 = bp)
    (saved : readLE m (sp + 232) 8 = ra) (canonical : ra.toNat < 2 ^ 47) :
    Returns p ⟨btcdAMD64NextBase, r, f, m, fs⟩
      (fun t => Success sp ra bp (r 14) fs t ∧ t.mem = stoppedMemory m sp) := by
  have access := layout.entry stack tok guard
  have obj : Apart (r 4 - 8) (r 0) 88 := by
    rw [stack, tok]
    exact (below sp).field 112 88 (by decide)
  obtain ⟨before, ⟨pc, rs, flags, out, tls⟩, path, _, last, dest, top, _, g, seg, low, high,
    zero, mem⟩ :=
    Next.checked_stopped r f m fs access next (by rwa [stack]) (by rw [stack]; exact layout.away)
      obj (by rw [stack, link]; decide) (by rwa [tok])
  dsimp only at dest top g seg low high zero mem
  rw [stack, link] at dest
  rw [stack] at top
  rw [stack, base] at mem
  subst pc tls out
  have joined := path.tail last
  have loaded := Eval.preserve joined parser layout.parser
  have ret : readLE (stoppedMemory m sp) (sp + 232) 8 = ra :=
    (read_after_spill _ _ _ _ _ ((below sp).field 232 8 (by decide))).trans saved
  have frame : readLE (stoppedMemory m sp) (sp + 224) 8 = bp :=
    (read_after_spill _ _ _ _ _ ((below sp).field 224 8 (by decide))).trans bpSlot
  have table : readLE (stoppedMemory m sp) (sp + 184) 8 = 0 :=
    (read_after_spill _ _ _ _ _ ((below sp).field 184 8 (by decide))).trans itab
  have payload : readLE (stoppedMemory m sp) (sp + 192) 8 = 0 :=
    (read_after_spill _ _ _ _ _ ((below sp).field 192 8 (by decide))).trans data
  apply Returns.prepend joined
  rw [← g]
  exact finish loaded layout.parser layout.read top zero (low.trans lo) (high.trans hi)
    frame ret canonical table payload

/-- A version-zero empty script returns a nil error through both checked
returns. The script pointer and capacity can be arbitrary. -/
theorem returns_empty (layout : Layout p sp)
    (parser : Mapped btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses m)
    (next : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : r 4 = sp + 232) (version : r 0 = 0) (empty : r 1 = 0)
    (lo : r 46 = 0) (hi : r 47 = 0)
    (canonical : (readLE m (sp + 232) 8).toNat < 2 ^ 47)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (outside : DisjointRead sp 256 (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < sp.toNat) :
    Returns p ⟨btcdAMD64CheckScriptParsesBase, r, f, m, fs⟩ (fun t =>
      Success sp (readLE m (sp + 232) 8) (r 5) (r 14) fs t ∧
      t.mem = stoppedMemory (initialized m sp r) sp) := by
  have space : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat := by
    have bound := layout.write.1
    rw [BitVec.toNat_add]
    change _ < (sp.toNat + 136) % 2 ^ 64
    omega
  obtain ⟨_, ⟨pc, rs, flags, out, tls⟩, path, dest, top, base, g, seg, low, high, tok, mem⟩ :=
    firstNext (f := f) (fs := fs) parser layout.parser layout.separate layout.write layout.read
      lo hi stack version guard space
  dsimp only at dest top base g seg low high tok mem
  subst pc tls out
  obtain ⟨_, len, _, cursor, _, itab, data⟩ := receiver m sp r
  have done : Stopped (initialized m sp r) (sp + 112) := by
    right
    rw [len, cursor, empty]
  obtain ⟨link, bpSlot, saved⟩ := links m sp r
  rw [show sp + 0 = sp from BitVec.add_zero _] at link
  have free : (readLE (initialized m sp r) (rs 14 + 16) 8).toNat < sp.toNat := by
    rw [g, initialized_framed _ _ _ _ _ outside]
    exact room
  have loaded := Eval.preserve path parser layout.parser
  have token := Eval.preserve path next layout.next
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] at itab data
  apply Returns.prepend path
  rw [← g]
  exact exhausted layout loaded token top tok base low high link (by rwa [g]) free done
    itab data bpSlot saved canonical

/-- Reads outside the parser frame and nested BP spill retain their values. -/
theorem empty_read {a : Word} {n : Nat} (frame : DisjointRead sp 256 a n)
    (belowFrame : Apart (sp - 8) a n) :
    readLE (stoppedMemory (initialized m sp r) sp) a n = readLE m a n :=
  (read_after_spill _ _ _ _ _ belowFrame).trans (initialized_framed m sp r _ _ frame)

/-- The original caller's link survives the nested call. -/
theorem caller_link (m : Memory) (sp : Word) (r : Nat → Word) :
    readLE (stoppedMemory (initialized m sp r) sp) (sp + 232) 8 = readLE m (sp + 232) 8 :=
  (read_after_spill _ _ _ _ _ ((below sp).field 232 8 (by decide))).trans (links m sp r).2.2

end BtcLean.Impl.ISA.X86.Parse
