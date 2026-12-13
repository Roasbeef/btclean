import BtcLean.Impl.ISA.X86.EngineLoop

/-!
  # Passing each script to the x86-64 parser

  The loop checks the signed slice length against MaxScriptSize.
  The two local stores save the index and the address of the header
  across the parser call.

  Checked claims:
  * Either in-range index passes the loop test. At a nonnegative
    length of at most 10000 the callee gets the three header words,
    script version zero and the linked return address.
  * The linked constructor reaches the first call after two allocations.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 16384

variable {live : Word → Prop} {respond : State → Option State}
  {p : Permissions} {r : Nat → Word} {m : Memory}
  {sp fs cursor script cap : Word} {f : Flags} {i n : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x
private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The constructor saves the loop index and cursor, then pushes the
linked return PC for checkScriptParses. -/
def saveIteration (m : Memory) (sp cursor : Word) (i : Nat) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 104) (word i)) (sp + 168) cursor)
    (sp + 0) (btcdAMD64NewEngineBase + 1212)

/-- The linked call passes version zero and the current script slice. -/
def ParseRequest (m : Memory) (sp g fs cursor script len cap : Word) (i : Nat) (s : State) : Prop :=
  s.pc = btcdAMD64CheckScriptParsesBase ∧ s.regs 4 = sp ∧ s.regs 5 = sp + 192 ∧
  s.regs 14 = g ∧ s.fsBase = fs ∧ s.regs 46 = 0 ∧ s.regs 47 = 0 ∧
  s.regs 0 = 0 ∧ s.regs 3 = script ∧ s.regs 1 = len ∧ s.regs 7 = cap ∧
  s.mem = saveIteration m sp cursor i

/-- A slice at either loop index with length at most MaxScriptSize
reaches checkScriptParses with its pointer, length and capacity. -/
theorem requestParse (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead sp 296 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (write : UserSpan p.writable sp 296)
    (read : UserSpan p.readable cursor 24)
    (apart : DisjointRead sp 296 cursor 24)
    (slice : SliceAt m cursor script (word n) cap)
    (stack : r 4 = sp + 8) (base : r 5 = sp + 192) (lo : r 46 = 0) (hi : r 47 = 0)
    (ptr : r 0 = cursor) (index : r 3 = word i)
    (range : i < 2) (size : n ≤ 10000) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 1159, r, f, m, fs⟩
      (ParseRequest m sp (r 14) fs cursor script (word n) cap i) := by
  x86_block mapped
  rw [index, ite_eq_right (by interval_cases i <;> decide)]
  x86_block mapped
  simp only [ptr, zeroAdd]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [slice.2.1]
  rw [word_signed (by omega), ite_eq_right (by
    intro yes
    have h := of_decide_eq_true yes
    change (10000 : Int) < (n : Int) at h
    omega)]
  have initial : Framed m m sp 296 := fun _ _ _ => rfl
  x86_block mapped
  iterate 2
    simp only [stack, ptr, index, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
    refine ⟨Spend.xSlot write (by decide), ?_⟩
    x86_engine_store mapped safe
  rename_i image filled
  simp only [stack, ptr, zeroAdd, addZero, BitVec.add_assoc,
    BitVec.sub_eq_add_neg, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨by simpa using read.field 0 8 (by decide), Spend.xSlot read (by decide), ?_⟩
  have head : readLE m cursor 8 = script := by simpa using slice.1
  have source := (filled cursor 8 (fun j hj => apart j (by omega))).trans head
  have capacity := (filled _ _ (apart.field 16 8 (by decide))).trans slice.2.2
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, ?_, base, rfl, rfl, lo, hi,
    rfl, source, rfl, capacity, rfl⟩
  · dsimp only
    decide
  · exact addZero sp

/-- Saving the index, cursor and link leaves all bytes outside the
constructor frame unchanged. -/
theorem saveIteration_framed (m : Memory) (sp cursor : Word) (i : Nat) :
    Framed m (saveIteration m sp cursor i) sp 296 :=
  Framed.write (by decide) (Framed.write (by decide) (Framed.write (by decide)
    (fun _ _ _ => rfl)))

/-- The callee sees the linked return address on the stack and the
loop index and header address in their respective slots. -/
theorem ParseRequest.saved {g len : Word} {s : State}
    (h : ParseRequest m sp g fs cursor script len cap i s) :
    readLE s.mem sp 8 = btcdAMD64NewEngineBase + 1212 ∧
    readLE s.mem (sp + 104) 8 = word i ∧ readLE s.mem (sp + 168) 8 = cursor := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, mem⟩ := h
  rw [mem]
  constructor
  · unfold saveIteration
    rw [addZero]
    exact Scan.read_eight ..
  simp (disch := decide) only [saveIteration, DisjointRead.read_field, Scan.read_eight]
  trivial

/-- The constructor passes the selected input's unlocking script
to the parser first when the script fits within MaxScriptSize. -/
theorem AtLoop.first {vm pair : Word} {s : State}
    (env : Setup p live sp m) (loop : AtLoop p live sp fs vm pair m r script (word n) cap s)
    (size : n ≤ 10000) :
    CheckedArrives p s (ParseRequest s.mem sp (r 14) fs pair script (word n) cap 0) := by
  have image := (env.after loop.kept).engine
  have both : UserSpan p.readable pair 48 := loop.array.1.2.1
  have read : UserSpan p.readable pair 24 := by simpa using both.field 0 24 (by decide)
  have away : DisjointRead sp 296 pair 24 := fun j hj => loop.array.2.2.2.flip j (by omega)
  have run := requestParse (r := s.regs) (i := 0) (fs := s.fsBase) (f := s.flags)
    image.1 image.2.1 image.2.2.2 env.write read away loop.unlocking loop.top loop.base
    loop.low loop.high loop.cursor loop.index (by decide) size
  rw [loop.thread, ← loop.pc] at run
  rw [← loop.segment]
  exact run

/-- With a nonempty pair, a locking script of length other than 23
and an unlocking script within MaxScriptSize, the two allocations
are followed by the first parser call. Both P2SH settings are covered
with CLEANSTACK, SIGPUSHONLY and the write barrier disabled. -/
theorem enterParser {i count len : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count len)
    (nonempty : word len ≠ 0 ∨ r 3 ≠ 0)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false) (short : r 3 ≠ 23)
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat)
    (size : len ≤ 10000) (runtime : Objects p live respond sp fs r f m) :
    ∃ vm pair t s, ViaPair p live respond sp fs vm pair r f m t ∧
      AtLoop p live sp fs vm pair m r e.script (word len) e.cap t ∧ CheckedTrace p t s ∧
      ParseRequest t.mem sp (r 14) fs pair e.script (word len) e.cap 0 s := by
  obtain ⟨vm, pair, t, path, loop⟩ :=
    enterLoop env e nonempty clean push short stack lo hi guard room runtime
  obtain ⟨_, s, trace, req⟩ := loop.first env size
  exact ⟨vm, pair, t, s, path, loop, trace, req⟩

end BtcLean.Impl.ISA.X86.NewEngine
