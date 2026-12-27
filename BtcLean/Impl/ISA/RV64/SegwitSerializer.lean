import BtcLean.Impl.ISA.RV64.SegwitOpening
import BtcLean.Impl.ISA.RV64.SegwitOutputs
import BtcLean.Impl.ISA.RV64.SegwitScriptRun
import BtcLean.Impl.ISA.RV64.SegwitTail

/-!
  # The btcd BIP143 serializer on RV64

  The closure of calcWitnessSignatureHashRaw writes ten fields to the digest.
  The join of the steps gives the message of the BIP143 definition.

  Checked claims:
  * The closure appends `witnessV0Preimage` for the script code that btcd
    derives from its argument, for every hash type.
-/

namespace BtcLean.Impl.ISA.RV64.Segwit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize BtcLean.Script.Sighash

variable {p : Permissions} {lib : Library} {H : GoHeap} {c : Word} {depth e fee i : Nat}
  {I : Word → Prop} {start : Memory} {v : Args} {raw : List UInt8}

/-- A bound for the heap that the serializer uses. -/
def total (H : GoHeap) (fee : Nat) : Nat :=
  H.charge 8 + H.charge 32 + H.charge 4 + (6 * H.charge 1 + fee) +
    (H.charge 32 + (H.charge 120 + fee + fee + fee))

/-- The closure appends the BIP143 message. -/
theorem serializes (env : Env p lib H (depth - 200) I start e fee v raw i) (hashed : Hashed start v)
    (deep : 200 ≤ depth) (access : c.toNat % 8 = 0 ∧ Span p.readable c 72 ∧ Span I c 72)
    (args : v.Captured start c) :
    HashDriver.Serializes p lib H depth (total H fee) I start here c
      (witnessV0Preimage (WitnessScriptCode.expand raw) (UInt64.ofBitVec v.amount)
        (TxRead.body start v.tx) i v.hashType) := by
  intro s pc closure even f table cached sink room
  unfold total at room ⊢
  obtain ⟨sp, base'⟩ : ∃ sp, sp = s.regs 2 - word 200 := ⟨_, rfl⟩
  have stack : s.regs 2 = sp + 200 := by rw [base']; exact (BitVec.sub_add_cancel _ _).symm
  have frame : GoFrame p H ⟨sp, depth - 200, 224⟩ (s.regs 27) I start s.mem := by
    rw [base']
    exact f.callee (k := 200) (d := depth - 200) (top := 224) (by dsimp only; omega)
      (by decide : 224 ≤ 200 + 24) rfl
  have owned : GoSink p H ⟨sp, depth - 200, 224⟩ I (s.regs 11) [] s.mem := by
    refine ⟨?_, sink.aligned, sink.stream⟩
    rw [base']
    exact sink.toGoOwned.callee f (k := 200) (d := depth - 200) (top := 224) (by dsimp only; omega)
      (by decide : 224 ≤ 200 + 24)
  have long := env.size.2.2.2
  refine env.opening frame pc stack rfl closure access args owned table cached (by omega)
    fun s1 o z a0 h1 => ?_
  refine h1.prevouts env hashed a0 (by omega) fun s2 h2 => ?_
  refine h2.sequences env hashed (by omega) fun s3 h3 => ?_
  refine h3.outpoint env (by omega) (by omega) fun s4 h4 => ?_
  refine h4.scriptCode env (by omega) (by omega) fun s5 h5 => ?_
  refine h5.amount env (by omega) fun s6 h6 => ?_
  refine h6.sequence env (by omega) fun s7 h7 => ?_
  refine h7.outputs env hashed (by omega) (by omega) fun s8 h8 => ?_
  refine h8.lockTime env (by omega) fun s9 h9 => ?_
  refine h9.hashType env (by omega) fun s10 h10 => ?_
  refine .block (h10.leave env (link := s.regs 1) (by unfold base saved; field_mem) even)
    fun t ⟨tpc, t2, t27, tm⟩ => .done ⟨⟨tpc, t2.trans stack.symm, t27⟩, ?_, ?_⟩
  · have input : (TxRead.body start v.tx).inputs.val[i]? =
        some (TxRead.input start (row start v i)) := by
      rw [List.getElem?_eq_getElem (by rw [TxRead.body_inputs]; exact env.index.2)]
      exact congrArg some (List.getElem_ofFn _)
    rw [tm, witnessV0Preimage_eq _ _ _ _ input]
    exact h10.seat.sink.stream
  rw [tm]
  have effect := h10.seat.effect
  rw [base'] at effect
  refine f.lift (k := 200) (by dsimp only; omega) effect fun r mem => ?_
  simp only [area, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact .inr ⟨_, .head _, .refl _⟩
  · exact .inl (.refl _)
  refine .inr ⟨_, .tail _ (.head _), ?_⟩
  rw [← base', stack, BitVec.add_assoc]
  exact .refl _

end BtcLean.Impl.ISA.RV64.Segwit
