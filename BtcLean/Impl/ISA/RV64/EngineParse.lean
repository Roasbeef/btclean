import BtcLean.Impl.ISA.RV64.EngineLoop

/-!
  # Passing each script to the RV64 parser

  The loop checks the signed slice length against MaxScriptSize.
  The two local stores save the index and the address of the header
  across the parser call.

  Checked claims:
  * Either in-range index passes the loop test. At a nonnegative
    length of at most 10000 the callee gets the three header words,
    script version zero and the linked return address.
  * The linked constructor reaches the first call after two allocations.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 16384

variable {live : Word → Prop} {respond : State → Option State}
  {p : Permissions} {r : Nat → Word} {m : Memory}
  {sp cursor script cap : Word} {i n : Nat}

/-- Save the loop index and cursor before calling checkScriptParses. -/
def saveIteration (m : Memory) (sp cursor : Word) (i : Nat) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 104) (word i)) (sp + 176) cursor

/-- The linked call passes version zero and the current script slice. -/
def ParseRequest (m : Memory) (sp g cursor script len cap : Word) (i : Nat) (s : State) : Prop :=
  s.pc = btcdRV64CheckScriptParsesBase ∧ s.regs 1 = btcdRV64NewEngineBase + 930 ∧
  s.regs 2 = sp ∧ s.regs 27 = g ∧ s.regs 10 = 0 ∧ s.regs 11 = script ∧
  s.regs 12 = len ∧ s.regs 13 = cap ∧ s.mem = saveIteration m sp cursor i

/-- A slice at either loop index with length at most MaxScriptSize
reaches checkScriptParses with its pointer, length and capacity. -/
theorem requestParse (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead sp 296 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (write : Span p.writable sp 296) (top : sp.toNat % 8 = 0)
    (read : Span p.readable cursor 24) (aligned : cursor.toNat % 8 = 0)
    (apart : DisjointRead sp 296 cursor 24)
    (slice : SliceAt m cursor script (word n) cap)
    (stack : r 2 = sp) (ptr : r 10 = cursor) (index : r 11 = word i)
    (range : i < 2) (size : n ≤ 10000) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 894, r, m⟩
      (ParseRequest m sp (r 27) cursor script (word n) cap i) := by
  rv_block mapped
  rw [index, word_signed (by omega)]
  rw [ite_eq_right (by
    intro yes
    have h := of_decide_eq_true yes
    change (2 : Int) ≤ (i : Int) at h
    omega)]
  rv_block mapped
  simp only [ptr]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [slice.2.1, word_signed (by omega)]
  rw [ite_eq_right (by
    intro yes
    have h := of_decide_eq_true yes
    change (10000 : Int) < (n : Int) at h
    omega)]
  have initial : Framed m m sp 296 := fun _ _ _ => rfl
  rv_block mapped
  iterate 2
    simp only [stack, ptr, index, store64]
    refine ⟨Spend.rvSlot write top (by decide) (by decide) (by decide), ?_⟩
    rv_engine_store mapped safe
  rename_i image filled
  simp only [ptr]
  refine ⟨⟨aligned, by simpa using read.field 0 8 (by decide)⟩, ?_⟩
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  have head : readLE m cursor 8 = script := by simpa using slice.1
  refine ⟨_, .refl, rfl, rfl, stack, rfl, rfl, ?_, rfl, ?_, rfl⟩
  · exact (filled _ _ (fun j hj => apart j (by omega))).trans head
  · exact (filled _ _ (apart.field 16 8 (by decide))).trans slice.2.2

/-- Both local stores leave every byte outside the frame unchanged. -/
theorem saveIteration_framed (m : Memory) (sp cursor : Word) (i : Nat) :
    Framed m (saveIteration m sp cursor i) sp 296 :=
  Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))

/-- Both the index and the cursor can be recovered after preparing
the call. -/
theorem ParseRequest.saved {g len : Word} {s : State}
    (h : ParseRequest m sp g cursor script len cap i s) :
    readLE s.mem (sp + 104) 8 = word i ∧ readLE s.mem (sp + 176) 8 = cursor := by
  rw [h.2.2.2.2.2.2.2.2]
  simp (disch := decide) only [saveIteration, DisjointRead.read_field, Scan.read_eight]
  trivial

/-- At the loop reached from entry, the in-range unlocking script is
passed to the linked parser first. -/
theorem AtLoop.first {vm pair : Word} {s : State}
    (env : Setup p live sp m) (loop : AtLoop p live sp vm pair m r script (word n) cap s)
    (size : n ≤ 10000) :
    CheckedArrives p s (ParseRequest s.mem sp (r 27) pair script (word n) cap 0) := by
  obtain ⟨pc, top, g, ptr, idx, _, array, _, first, _, _, _, _, kept⟩ := loop
  have image := (env.after kept).engine
  have read : Span p.readable pair 24 := by simpa using array.1.2.1.field 0 24 (by decide)
  have away : DisjointRead sp 296 pair 24 := fun j hj => array.2.2.2.flip j (by omega)
  have run := requestParse (r := s.regs) (i := 0) image.1 image.2.1 image.2.2.2 env.write
    env.aligned read array.2.2.1 away first top ptr idx (by decide) size
  rw [g, ← pc] at run
  exact run

/-- With a nonempty pair, a locking script of length other than 23
and an unlocking script within MaxScriptSize, the two allocations
are followed by the first parser call. Both P2SH settings are covered
with CLEANSTACK, SIGPUSHONLY and the write barrier disabled. -/
theorem enterParser {i count len : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count len)
    (nonempty : word len ≠ 0 ∨ r 11 ≠ 0)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0) (short : r 11 ≠ 23)
    (stack : r 2 = sp + 200)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (size : len ≤ 10000) (runtime : Objects p live respond sp r m) :
    ∃ vm pair t s, ViaPair p live respond sp vm pair r m t ∧
      AtLoop p live sp vm pair m r e.script (word len) e.cap t ∧ CheckedTrace p t s ∧
      ParseRequest t.mem sp (r 27) pair e.script (word len) e.cap 0 s := by
  obtain ⟨vm, pair, t, path, loop⟩ :=
    enterLoop env e nonempty clean push short stack guard room runtime
  obtain ⟨s, trace, req⟩ := loop.first env size
  exact ⟨vm, pair, t, s, path, loop, trace, req⟩

end BtcLean.Impl.ISA.RV64.NewEngine
