import BtcLean.Impl.ISA.RV64.CoreLegacyInputs
import BtcLean.Impl.ISA.RV64.CoreLegacyOutputs
import BtcLean.Impl.ISA.RV64.CoreLegacyRequest

/-!
  # RV64 SignatureHash for any legacy call

  The routine is followed from its entry to its return, for every hash
  type, transaction and script code within the stated bounds.

  Checked claims:
  * The result buffer holds the reference legacy signature hash.
  * The callee-saved registers are restored, and only the result and the
    routine's stack block have changed.
-/

namespace BtcLean.Impl.ISA.RV64.CoreLegacy

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash
open BtcLean.Serialize
open CoreSha (Service library saved)
open Core.Legacy (inputCount outputCount inputRecords outputRecords)
open Eval.WitnessHash

set_option maxRecDepth 65536

variable {p : Permissions} {sp cell guard script data tx dst : Word} {code : List UInt8}
  {ext : Bool} {body : TxBody} {i : Nat} {method : UInt8} {s t : State}

/-- The message of the two loops and the trailer is the reference
preimage. -/
private theorem preimage (valid : i < body.inputs.val.length)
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

/-- The ranges that the prologue and the first test change. -/
private def opening : List (Word × Nat) := [(0#64, 832)]

/-- The frame after the first test still holds the saved values. -/
private theorem opened
    (mem : t.mem = storeLE 8 (framed s.mem sp guard s.regs) (sp + 8#64)
      (fullWord method &&& 31#64)) :
    Changes (spots sp opening) s.mem t.mem ∧ Kept t.mem sp guard s.regs := by
  have store : Changes (spots sp [(8#64, 8)]) (framed s.mem sp guard s.regs) t.mem :=
    mem ▸ spotStore (r := (8#64, 8)) (by simp) (by decide) _ _
  exact ⟨(framed_changes _ _ _ _).trans (StackBlock.spots_cover store (by decide)),
    (framed_kept _ _ _ _).after store fun q mem => clearSpot sp q.1 q.2
      ((by decide : ∀ q ∈ slots, ∀ r ∈ [((8#64, 8) : Word × Nat)], ∀ j : Fin q.2,
        r.2 ≤ (q.1 + BitVec.ofNat 64 j.val - r.1).toNat) q mem)⟩

/-- The constant result returns to the caller. -/
private theorem constant
    (r : Request p sp cell guard s script data tx dst code ext body i method)
    (pc : t.pc = here + 1278) (live : Entered sp tx script dst i s.regs t.regs)
    (first : Changes (spots sp opening) s.mem t.mem) (held : Kept t.mem sp guard s.regs) :
    Served p (library p) (Returned sp dst one.bytes s) t := by
  have fit : Within opening := by decide
  have env := r.reading.env.within first fit
  have w := closer env r.write
  have image : Btcd.RiscV.Text.Mapped coreRV64LegacyOneBase coreRV64LegacyOne t.mem :=
    first.mapped (r.oneRange.2.clear fit) r.one
  have source : ShaReply.argument t.mem coreRV64LegacyOneBase 32#64 = one.bytes := by
    refine ShaReply.reads (by rw [one_bytes]; rfl) (by rw [one_bytes]; decide) fun j hj => ?_
    have bytes : coreRV64LegacyOne = (one.bytes.map UInt8.toBitVec).toArray := by
      rw [one_bytes]
      decide
    rw [bytes] at image
    have byte := image j (by simpa using hj)
    rwa [getElem!_pos _ _ (by simpa using hj), List.getElem_toArray, List.getElem_map] at byte
  have clear : Clear (spots sp quiet) coreRV64LegacyOneBase 32 := r.oneRange.2.clear (by decide)
  have away : Clear (spots sp quiet) dst 32 := r.dest.2.clear (by decide)
  have low {a : Word} {n : Nat} (h : Clear (spots sp quiet) a n) :
      DisjointRead (sp + below.1) 4096 a n :=
    h (sp + below.1, below.2) (by simp [spots, quiet])
  obtain ⟨pc0, g, m⟩ := t
  obtain rfl : pc0 = _ := pc
  have pt : Point sp m (closing sp dst) g 1278 ⟨here + 1278, g, m⟩ :=
    ⟨rfl, live.top, fun _ _ => rfl, .refl⟩
  refine pt.copy env w.own w.low (constantSite env live.top live.dst
    (CoreSpend.first_access r.oneSlot.1 (by decide) 8 (by decide) (by decide))
    ((r.oneSlot.keep first fit).trans r.oneEntry)) Changes.refl (by simp [closing])
    r.oneRange.1 r.apart.1 (low clear) (low away) (by decide) fun v pt digest delta => ?_
  have env1 := env.after pt.mem w.own
  obtain ⟨pc1, g1, m1⟩ := v
  obtain rfl : pc1 = _ := pt.pc
  obtain ⟨u, path, rfl⟩ := constantNext (g := g1) env1
  refine .code path (r.leave held first fit rfl pt.top ((pt.kept 3 (by decide)).trans live.gp)
    ((pt.kept 4 (by decide)).trans live.tp) ?_ (digest.trans source))
  refine pt.mem.mono fun q mem => ?_
  rcases List.mem_cons.mp mem with rfl | mem
  · exact List.mem_cons_self
  · obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨o, (by decide : ∀ q ∈ quiet, q ∈ hot) o own, rfl⟩)

/-- From its entry to its return, RV64 SignatureHash stores the legacy
signature hash of the script code for the input at the given index. -/
theorem legacyHash (r : Request p sp cell guard s script data tx dst code ext body i method) :
    Served p (library p) (Returned sp dst (legacyBody code body i method.toUInt32).bytes s) s := by
  have valid := r.valid
  have few := r.object.inputCount
  have many := r.object.outputCount
  obtain ⟨t, path, pc, mem, live⟩ := r.enter
  obtain ⟨first, held⟩ := opened mem
  refine .code path ?_
  by_cases regular : isSingle method.toUInt32 = true ∧ body.outputs.val.length ≤ i
  · rw [ite_eq_left regular] at pc
    rw [legacyBody, ite_eq_right (by simp [legacyHashes, regular])]
    exact constant r pc live first held
  rw [ite_eq_right regular] at pc
  have fit : Within opening := by decide
  have small := r.reading.small
  have object := r.object.after first fit
  refine loops (r.reading.after first fit) object r.txEven
    (((r.object.header.head 8 (by decide)).keep first fit) ▸ r.inputsEven)
    (((r.object.header.field 24 8 (by decide)).keep first fit) ▸ r.outputsEven) valid pc live
    ((held.regs (48#64, 14) (by simp [table])).trans r.typeArg)
    (by rw [mem]; exact Scan.read_eight _ _ _) fun u sg flow change => ?_
  have scripts : ∀ x ∈ body.outputs.val, x.scriptPubKey.code.val.length ≤ 2 ^ 31 := by
    intro x mem
    obtain ⟨n, found⟩ := List.getElem?_of_mem mem
    obtain ⟨data, row⟩ := r.object.output n x found
    exact Nat.le_of_lt row.small
  have inner := message_small (i := i) (method := method.toUInt32) few
    (show code.length ≤ 2 ^ 31 by omega)
  have extra := outputs_small (i := i) (method := method.toUInt32) many
    (Core.Legacy.outputCount_valid regular) scripts
  have nine := CompactSize.encode_length_le (UInt64.ofNat (inputCount body method.toUInt32))
  have four : (Codec.encode body.version).length = 4 := rfl
  have held := held.after change fun q mem => clearSpot sp q.1 q.2
    ((by decide : ∀ q ∈ slots, ∀ r ∈ setting, ∀ j : Fin q.2,
      r.2 ≤ (q.1 + BitVec.ofNat 64 j.val - r.1).toNat) q mem)
  have total : Changes (spots sp (opening ++ setting)) s.mem u.mem :=
    (StackBlock.spots_mono first fun q mem => List.mem_append_left _ mem).trans
      (StackBlock.spots_mono change fun q mem => List.mem_append_right _ mem)
  have five := r.five.keep total (by decide)
  refine inputVector sg ?_ (fun v flow => outputVector sg r.five (five.trans r.outputInverse)
    regular flow.tail ?_ fun w tail => trailer sg held r.typeArg r.destArg tail ?_ r.write r.dest
    fun x pc top gp tp change digest => r.leave held total (by decide) pc top gp tp change ?_)
    flow
  · rw [List.length_append]
    omega
  · simp only [List.length_append]
    omega
  · have := CompactSize.encode_length_le
      (UInt64.ofNat (outputCount body i method.toUInt32))
    simp only [List.length_append]
    omega
  · rw [digest, preimage valid regular, legacyBody, ite_eq_left
      (by simpa [legacyHashes, valid, imp_iff_not_or] using regular)]
    rfl

end BtcLean.Impl.ISA.RV64.CoreLegacy
