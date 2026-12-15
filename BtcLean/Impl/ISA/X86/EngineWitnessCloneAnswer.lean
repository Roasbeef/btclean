import BtcLean.Impl.ISA.X86.EngineWitnessCloneReply

/-!
  # Existence of each bounded transaction allocation

  Checked claims:
  * Every reached typed request with an admitted count gets a
    response for each choice of lower stack contents.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {site : CloneArray} {space : TxCopy.Allocation p site.base (site.width * n)}

/-- The measured descriptor fields and both bounds suffice for an
explicit fresh response, including both zero-count requests. -/
theorem answerClone (ask : CloneAsk site n a) (before : permissions.Within p)
    (space : TxCopy.Allocation p site.base (site.width * n))
    (small : n ≤ site.limit) (sizes : CloneTypes a.mem)
    (guard : readLE a.mem (0x6000 + 16) 8 = 0x7000) (scratch : Memory) :
    ∃ b, CloneReply site n space scratch a b := by
  obtain ⟨sp, _, thread, _, _⟩ := ask.caller
  obtain ⟨typ, len, cap⟩ := ask.args
  have k : n < 2 ^ 64 := small.trans_lt (by cases site <;> decide)
  have count : (a.regs 1).toNat = n := by
    rw [cap, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt k]
  have stride : (word site.width).toNat = site.width := by cases site <;> decide
  have exactSize : readLE a.mem (a.regs 0) 8 = word site.width ∧
      readLE a.mem (a.regs 0 + 8) 8 = site.ptrs := by rw [typ]; exact sizes site
  have oldRead {x : Word} {l : Nat} (hi : x.toNat + l ≤ 0x4070000) :
      UserSpan p.readable x l := (readable hi).mono (fun y h => ⟨h.1, before.2.1 y h.2⟩)
  refine ⟨resume a (site.address n) (LegacyBuffer.clear (clobber a.mem scratch cloneSP)
      (site.address n) (word (site.width * n))),
    ask, before, ?_, exactSize, ⟨?_, ?_⟩, ?_, ?_,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, CloneArray.keeps small space scratch⟩,
    rfl, space.prior, CloneArray.returned small space, ?_⟩
  · rw [typ]
    exact oldRead (by cases site <;> decide)
  · rw [thread]
    exact oldRead (by decide)
  · rw [sp]
    exact oldRead (by decide)
  · have stack : UserSpan permissions.writable 0x7000 (shaScratch cloneSP) :=
      writable (by decide) (by decide)
    exact stack.mono (fun y h => ⟨h.1, before.2.2 y h.2⟩)
  · unfold cloneReply
    dsimp only
    rw [ite_eq_left ⟨ask.pc, sp, ask.link, thread, by rw [thread, guard]; decide,
      typ, exactSize.1, exactSize.2, len.trans cap.symm, count.trans_le small⟩,
      count, exactSize.1, stride]
  intro j hj
  exact LegacyBuffer.clear_byte j (hj.trans_eq (CloneArray.size small).symm)

/-- Each response resumes immediately after the call and restores the caller. -/
theorem CloneReply.returns (reply : CloneReply site n space scratch a b) :
    b.pc = btcdAMD64ShallowCopyTxBase + site.link ∧ b.regs 4 = cloneSP + 8 ∧
    b.regs 5 = cloneSP + 232 ∧ b.regs 14 = 0x6000 ∧ b.fsBase = a.fsBase ∧
    b.regs 46 = 0 ∧ b.regs 47 = 0 := by
  obtain ⟨pc, sp, bp, g, tls, low, high, _⟩ := reply.caller
  obtain ⟨top, old, thread, l, h⟩ := reply.ask.caller
  rw [top] at pc sp
  exact ⟨pc.trans reply.ask.link, sp, bp.trans old, g.trans thread, tls, low.trans l, high.trans h⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
