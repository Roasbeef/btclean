import BtcLean.Impl.ISA.X86.LegacyHashSetup
import BtcLean.Impl.ISA.X86.LegacyHashTrailer

/-!
  # x86-64 SignatureHash for any legacy call

  The routine is followed from its entry to its return, for every hash
  type, transaction and script code within the stated bounds.

  Checked claims:
  * The result buffer holds the reference legacy signature hash.
  * The callee-saved registers are restored, and only the result and the
    routine's stack block have changed.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyAny

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Sighash
open BtcLean.Serialize
open WitnessHash
open LegacyHash (AtChoice destination)
open Core.Legacy (inputCount outputCount inputRecords outputRecords)
open CoreSha (Service library)

set_option maxRecDepth 65536

variable {p : Permissions} {sp script tx dst data : Word} {code : List UInt8} {body : TxBody}
  {i : Nat} {method : UInt8} {s t : State} {m heap : Memory} {post : State → Prop}

/-- The message of the two loops and the trailer is the reference
preimage. -/
theorem preimage (valid : i < body.inputs.val.length)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i)) :
    Codec.encode body.version ++
      CompactSize.encode (UInt64.ofNat (inputCount body method.toUInt32)) ++
      inputRecords code body i method.toUInt32 (inputCount body method.toUInt32) ++
      (CompactSize.encode (UInt64.ofNat (outputCount body i method.toUInt32)) ++
        outputRecords body i method.toUInt32 (outputCount body i method.toUInt32)) ++
      Codec.encode body.lockTime ++ Codec.encode method.toUInt32 =
        legacyPreimage code body i method.toUInt32 := by
  rw [Core.Legacy.outputs_all regular, List.append_assoc (Codec.encode body.version),
    Core.Legacy.inputs_all valid]
  rfl

private theorem kept (h : AtChoice p here sp s i method t 171) :
    Kept t.mem sp (readLE s.mem (s.fsBase + 40) 8) s.regs := by
  obtain ⟨-, full, -, dest, guard⟩ := h.slots
  obtain ⟨b3, b5, b12, b13, b14, b15⟩ := h.saves
  exact ⟨full, dest, guard, b3, b5, b12, b13, b14, b15⟩

private theorem message_small (few : body.inputs.val.length ≤ 2 ^ 15)
    (small : code.length ≤ 2 ^ 31) {method : UInt32} :
    (inputRecords code body i method (inputCount body method)).length ≤ 2 ^ 47 := by
  have count : inputCount body method ≤ 2 ^ 15 := by
    unfold inputCount
    split <;> omega
  calc _ ≤ _ := Core.Legacy.inputRecords_le
    _ ≤ 2 ^ 15 * (64 + 2 ^ 31) := Nat.mul_le_mul count (by omega)
    _ ≤ _ := by decide

private theorem outputs_small (many : body.outputs.val.length ≤ 2 ^ 17) {method : UInt32}
    (total : outputCount body i method ≤ body.outputs.val.length)
    (small : ∀ x ∈ body.outputs.val, x.scriptPubKey.code.val.length ≤ 2 ^ 31) :
    (outputRecords body i method (outputCount body i method)).length ≤ 2 ^ 49 := by
  calc _ ≤ _ := Core.Legacy.outputRecords_le small
    _ ≤ 2 ^ 17 * (64 + 2 ^ 31) := Nat.mul_le_mul_right _ (total.trans many)
    _ ≤ _ := by decide

/-- From its entry to its return, x86-64 SignatureHash stores the legacy
signature hash of the script code for the input at the given index. -/
theorem legacyHash (r : Request p sp s script data tx dst code body i method) :
    Served p (library p)
      (WitnessHash.Returned sp dst (legacyBody code body i method.toUInt32).bytes s) s := by
  have valid := r.valid
  have few := r.object.inputCount
  have many := r.object.outputCount
  obtain ⟨t, h⟩ := r.enter
  by_cases regular : isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i
  · rw [destination, ite_eq_left regular] at h
    obtain ⟨u, path, back⟩ := r.constant h
    refine .code path (.done ?_)
    rw [legacyBody, ite_eq_right (by simp [legacyHashes, regular])]
    exact back
  rw [destination, ite_eq_right regular] at h
  have rd := r.reading
  have env := rd.env
  have small := rd.obj.small
  have first : Changes (spots sp [(0#64, 792)]) s.mem t.mem :=
    Changes.framed h.frame (by simp [spots])
  refine .code h.path (r.loops h fun u sg flow change => ?_)
  have scripts : ∀ x ∈ body.outputs.val, x.scriptPubKey.code.val.length ≤ 2 ^ 31 := by
    intro x mem
    obtain ⟨n, found⟩ := List.getElem?_of_mem mem
    obtain ⟨data, row⟩ := r.object.output n x found
    exact Nat.le_of_lt row.small
  have inner := message_small (i := i) (method := method.toUInt32) few small.le
  have extra := outputs_small (i := i) (method := method.toUInt32) many
    (Core.Legacy.outputCount_valid regular) scripts
  have nine := CompactSize.encode_length_le (UInt64.ofNat (inputCount body method.toUInt32))
  have four : (Codec.encode body.version).length = 4 := rfl
  refine inputVector sg ?_ (fun v flow => outputVector sg regular flow ?_ fun w tail =>
    trailer sg tail ?_ r.write r.dest fun x pt digest => ?_) flow
  · rw [List.length_append]
    omega
  · simp only [List.length_append]
    omega
  · have := CompactSize.encode_length_le
      (UInt64.ofNat (outputCount body i method.toUInt32))
    simp only [List.length_append]
    omega
  rw [preimage valid regular] at digest
  have sound : Within setting := by decide
  have fit : Within hot := by decide
  have away {a : Word} {n : Nat} (one : DisjointRead dst 32 a n) (two : Clear (spots sp hot) a n) :
      Clear ((dst, 32) :: spots sp hot) a n := by
    intro q mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact one
    · exact two q mem
  have env3 : Env p sp x.mem := by
    refine sg.env.after pt.mem fun q mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact r.write
    · obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
      exact env.store o.1 o.2 (fit o inside)
  have guard : readLE x.mem (s.fsBase + 40#64) 8 = readLE s.mem (s.fsBase + 40#64) 8 :=
    (pt.mem.read (away r.apart.2 (rd.tls.2.clear fit))).trans
      ((rd.tls.keep change sound).trans (rd.tls.keep first (by decide)))
  have link : readLE x.mem (sp + 792#64) 8 = readLE s.mem (sp + 792#64) 8 :=
    (pt.mem.read (away r.apart.1 (clearSpot sp _ _ (by decide)))).trans
      ((change.read (clearSpot sp _ _ (by decide))).trans
        (first.read (clearSpot sp _ _ (by decide))))
  have rest := ((kept h).after change fun q mem =>
    clearSpot sp q.1 q.2 ((by decide : ∀ q ∈ WitnessHash.slots, ∀ r ∈ setting, ∀ i : Fin q.2,
      r.2 ≤ (q.1 + BitVec.ofNat 64 i.val - r.1).toNat) q mem)).after pt.mem fun q mem =>
    away (r.dest.2.clear (os := WitnessHash.slots) (by decide) (sp + q.1, q.2)
      (List.mem_map.mpr ⟨q, mem, rfl⟩)).flip
      (clearSpot sp q.1 q.2 ((by decide : ∀ q ∈ WitnessHash.slots, ∀ r ∈ hot, ∀ i : Fin q.2,
        r.2 ≤ (q.1 + BitVec.ofNat 64 i.val - r.1).toNat) q mem))
  obtain ⟨pc, top, -, tls, df, change2⟩ := pt
  obtain ⟨c, g, f, mem, seg⟩ := x
  obtain rfl : c = here + 1107 := pc
  obtain rfl : seg = s.fsBase := tls
  replace guard : readLE mem (s.fsBase + 40) 8 = readLE s.mem (s.fsBase + 40) 8 := guard
  rw [← guard] at rest
  have near : UserSpan p.readable sp 800 := by simpa using r.stack.field 0 800 (by decide)
  obtain ⟨u, path, e1, e2, e3, e4, e5, e6⟩ :=
    finish (f := f) rest env3 top near rd.tls.1 link r.link
  refine .code path (.done ⟨?_, ?_, e5.trans r.destArg, e6, e3,
    path.direction.trans df, ?_, ?_⟩)
  · rw [r.top]
    exact e1
  · rw [r.top, BitVec.add_assoc]
    exact e4
  · rw [e2, digest, legacyBody, ite_eq_left
      (by simpa [legacyHashes, valid, imp_iff_not_or] using regular)]
    rfl
  · rw [e2]
    have one := spots_block (z := zone) (rs := []) (os := [(0#64, 792)]) first (by decide)
    have two := spots_block (z := zone) (rs := []) (os := setting) change sound
    refine ((one.trans two).mono (by simp)).trans (spots_block (rs := [(dst, 32)]) change2 fit)

end BtcLean.Impl.ISA.X86.Eval.LegacyAny
