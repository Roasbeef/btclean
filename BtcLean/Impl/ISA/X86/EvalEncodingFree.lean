import BtcLean.Impl.ISA.X86.EvalEncodingBranch

/-!
  # The external signature buffer release

  The slot used to pass the computed deletion count across free
  belongs to this caller. Its saved checker pointer remains at RSP.

  Checked claims:
  * The measured buffer goes into RDI and CALL pushes +846.
  * The linker's slot determines the jump from the real stub.
  * A return to +846 restores the count from the four-byte spill.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Encoding

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

/-- The caller saves the actual count above RSP, passes the indirect
pointer to free and pushes the return address below RSP. -/
theorem freeCall (code : Mapped coreAMD64EvalCheckSigBase coreAMD64EvalCheckSig m)
    (ex : UserSpan p.executable coreAMD64EvalCheckSigBase coreAMD64EvalCheckSig.size)
    (rsp : r 4 = sp) (read : UserSpan p.readable (sp + 80) 8)
    (write : UserSpan p.writable (sp + 8) 4) (link : UserSpan p.writable (sp - 8) 8) :
    CheckedArrives p ⟨coreAMD64EvalCheckSigBase + 832, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64FreePLTBase ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 (storeLE 4 m (sp + 8) (r 0)) (sp - 8)
        (coreAMD64EvalCheckSigBase + 846) ∧
      t.regs 4 = sp - 8 ∧ t.regs 7 = readLE m (sp + 80) 8 ∧
      ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → t.regs j = r j) := by
  x86_block code
  simp only [rsp, zeroAdd]
  refine ⟨read, write, ?_⟩
  have saved := code.afterStore 4 (r 0) (Payload.textAway write ex)
  x86_block saved
  simp only [rsp]
  refine ⟨link, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The linked free stub transfers to the actual resolved destination
and preserves all arguments and the return link. -/
theorem freeArrives {fn : Word}
    (mapped : Mapped coreAMD64FreePLTBase coreAMD64FreePLT m)
    (ex : UserSpan p.executable coreAMD64FreePLTBase coreAMD64FreePLT.size)
    (slot : UserSpan p.readable coreAMD64FreeSlot 8)
    (value : readLE m coreAMD64FreeSlot 8 = fn)
    (valid : fn.toNat < 2 ^ 47) :
    CheckedTrace p ⟨coreAMD64FreePLTBase, r, f, m, fs⟩ ⟨fn, r, f, m, fs⟩ := by
  suffices CheckedArrives p ⟨coreAMD64FreePLTBase + 0, r, f, m, fs⟩
      (fun t => t = ⟨fn, r, f, m, fs⟩) by
    obtain ⟨_, _, path, rfl⟩ := this
    exact path
  x86_block mapped
  change readLE m (coreAMD64FreePLTBase + 0xf65050#64) 8 = fn at value
  simp only [BitVec.reduceAdd, value]
  exact ⟨slot, valid, _, .refl, rfl⟩

/-- After free, the four-byte load zero-extends the previous count
to RAX before returning to the common test. -/
theorem reload (code : Mapped base coreAMD64EvalCheckSig m)
    (ex : UserSpan p.executable base coreAMD64EvalCheckSig.size)
    (rsp : r 4 = sp) (read : UserSpan p.readable (sp + 8) 4)
    (count : readLE m (sp + 8) 4 = word n) (bound : n ≤ 1) :
    CheckedArrives p ⟨base + 846, r, f, m, fs⟩ (fun t =>
      t.pc = base + 563 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs 4 = sp ∧ t.regs 0 = word n ∧
      ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → t.regs j = r j) := by
  x86_block code
  simp only [rsp, zeroAdd, count, Count.zeroWord (n := n) (by omega)]
  refine ⟨read, (ex.2 563 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · exact rsp
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end BtcLean.Impl.ISA.X86.Eval.Encoding
