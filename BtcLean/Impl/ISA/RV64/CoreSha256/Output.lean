import BtcLean.Impl.ISA.RV64.CoreSha256.Count
import BtcLean.Impl.ISA.Core.Bip143.OutputBytes

/-!
  # Core's output serializer on RV64

  The function writes an amount, a script length and the script to a hash
  object. A short script is stored in the script object, a longer one behind
  a pointer.

  Checked claims:
  * `leads_output`: afterwards the object took in the encoding of the output.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Bip143 (scriptLength scriptData outputBytes)
open BtcLean.Impl.ISA.Core.Sha
open BtcLean.Serialize
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m heap : Memory} {r u : Nat → Word}

/-- The size of a short script as the code computes it. -/
private theorem direct {x : Word} (small : x.toNat < 2 ^ 32)
    (low : ((x.setWidth 32).signExtend 64).toNat ≤ 28) :
    x.toNat ≤ 28 ∧ (x.setWidth 32).signExtend 64 = BitVec.ofNat 64 x.toNat ∧
      BitVec.ofNat 64 x.toNat <<< 32 >>> 32 = BitVec.ofNat 64 x.toNat := by
  have one : x < 4294967296#64 := BitVec.lt_def.mpr small
  have two : (x.setWidth 32).signExtend 64 ≤ 28#64 := BitVec.le_def.mpr low
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨BitVec.le_def.mp (by bv_decide : x ≤ 28#64), ?_, ?_⟩ <;> bv_decide

/-- The size of a longer script. The header has it with a bias of 29. -/
private theorem biased {x : Word} (small : x.toNat < 2 ^ 32)
    (high : ¬((x.setWidth 32).signExtend 64).toNat ≤ 28) :
    ¬x.toNat ≤ 28 ∧ (((x.setWidth 32).signExtend 64 + 18446744073709551587#64).setWidth 32
      |>.signExtend 64) <<< 32 >>> 32 = BitVec.ofNat 64 (x.toNat - 29) := by
  have one : x < 4294967296#64 := BitVec.lt_def.mpr small
  have two : ¬(x.setWidth 32).signExtend 64 ≤ 28#64 := fun h => high (BitVec.le_def.mp h)
  have big : ¬x ≤ 28#64 := by bv_decide
  have more : ¬x.toNat ≤ 28 := fun h => big (BitVec.le_def.mpr h)
  have same : BitVec.ofNat 64 (x.toNat - 29) = x - 29#64 := by bv_omega
  rw [same]
  exact ⟨more, by bv_decide⟩

/-- A short script lies in the object. -/
private theorem inside {x obj : Word} (size : readLE m (obj + 28#64) 4 = x)
    (low : x.toNat ≤ 28) : scriptLength m obj = x.toNat ∧ scriptData m obj = obj := by
  change readLE m (obj + 28) 4 = x at size
  rw [scriptLength, scriptData, size]
  exact ⟨ite_eq_left low, ite_eq_left low⟩

/-- A longer script lies behind a pointer. -/
private theorem behind {x obj : Word} (size : readLE m (obj + 28#64) 4 = x)
    (high : ¬x.toNat ≤ 28) :
    scriptLength m obj = x.toNat - 29 ∧ scriptData m obj = readLE m obj 8 := by
  change readLE m (obj + 28) 4 = x at size
  rw [scriptLength, scriptData, size]
  exact ⟨ite_eq_right high, ite_eq_right high⟩

/-- The bytes of the output in three parts. -/
private theorem parts {n : Nat} {a obj d : Word} (len : scriptLength m obj = n)
    (at_ : scriptData m obj = d) (small : n < 2 ^ 32) :
    outputBytes m a obj = Codec.encode (UInt64.ofBitVec a) ++
      CompactSize.encode (UInt64.ofBitVec (BitVec.ofNat 64 n)) ++ slice m d n := by
  rw [outputBytes, len, at_, argument_slice, word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  rfl

set_option maxRecDepth 65536 in
/-- `SerializeMany` writes the amount in A1 and the script at A2 to the object
at A0. -/
theorem leads_output (prog : Program p cell m) (cover : lib.Covers (helpers p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 1216#64, 1216))
    (ctx : Owned p.readable p.writable 8 (r 10, 104)) (obj : Shown p.readable 8 (r 12, 32))
    (data : Shown p.readable 1 (scriptData m (r 12), scriptLength m (r 12)))
    (one : Apart (r 2 - 1216#64, 1216) (r 10, 104)) (two : Apart (r 2 - 1216#64, 1216) (r 12, 32))
    (three : Apart (r 2 - 1216#64, 1216) (scriptData m (r 12), scriptLength m (r 12)))
    (four : Apart (r 10, 104) (r 12, 32))
    (five : Apart (r 10, 104) (scriptData m (r 12), scriptLength m (r 12))) :
    Leads p lib ⟨coreRV64OutputWriterBase, r, m⟩
      (Returned ⟨coreRV64OutputWriterBase, r, m⟩ [(r 10, 104), (r 2 - 1216#64, 1216)]
        fun _ heap => Taken m heap (r 10) (outputBytes m (r 11) (r 12))) := by
  have code := prog.methods .output
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed⟩ :=
    (⟨prog.slot, prog.slotFixed, prog.slotValue, prog.guard, prog.guardFixed⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)
  rv_run code
  rv_call leads_write (n := 8) ‹_› cover keep with q₁ heap₁ first ⟨_, one_⟩
  rv_run code
  have before : Taken m heap₁ (r 10) (Codec.encode (UInt64.ofBitVec (r 11))) := by
    refine cast (congrArg (Taken m heap₁ (r 10)) ?_)
      (((Taken.none m (r 10)).elsewhere (qs := [(r 2 - 1216#64, 1216)]) ?_ ?_).trans one_)
    · exact SerializerWord.read64 (by simp only [readMemory])
    · region
    · region
  have few := four_lt m (r 12 + 28#64)
  generalize hx : readLE m (r 12 + 28#64) 4 = x at few ⊢
  refine leads_branch (fun h => ?_) fun h => ?_
  · obtain ⟨low, eq, eq'⟩ := direct few h
    obtain ⟨len, at_⟩ := inside hx low
    rw [parts len at_ few]
    rw [len, at_] at data three five
    clear len at_
    generalize x.toNat = n at *
    rv_run code
    rw [eq, eq']
    rv_call leads_count ‹_› cover keep with q₂ heap₂ second two_
    rename_i two_
    rv_run code
    simp only [eq]
    refine leads_branch (fun h' => absurd h' ?_) fun h' => ?_
    · rw [← eq]
      omega
    rv_run code
    refine leads_branch (fun h' => ?_) fun h' => ?_
    · obtain rfl : n = 0 := by bv_omega
      rv_run code
      rv_run code
      rv_return
      exact cast (congrArg (Taken m heap₂ (r 10)) (List.append_nil _).symm) (before.trans two_)
    · rv_run code
      rw [eq']
      rv_call leads_write (n := n) ‹_› cover keep with q₃ heap₃ third ⟨_, three_⟩
      rv_run code
      rv_run code
      rv_return
      refine cast (congrArg (Taken m heap₃ (r 10)) ?_) ((before.trans two_).trans three_)
      refine congrArg _ (slice_changes (qs := [(r 2 - 1216#64, 1216), (r 10, 104)]) ?_ ?_) <;>
        region
  · obtain ⟨high, eq⟩ := biased few h
    obtain ⟨len, at_⟩ := behind hx high
    rw [parts len at_ (by omega)]
    rw [len, at_] at data three five
    clear len at_
    have less : x.toNat - 29 < 2 ^ 32 := by omega
    generalize x.toNat - 29 = n at *
    rv_run code
    rw [eq]
    rv_call leads_count ‹_› cover keep with q₂ heap₂ second two_
    rename_i two_
    rv_run code
    refine leads_branch (fun h' => ?_) fun h' => absurd (Nat.not_lt.mp h') h
    rv_run code
    refine leads_branch (fun h' => ?_) fun h' => ?_
    · obtain rfl : n = 0 := by bv_omega
      rv_run code
      rv_run code
      rv_return
      exact cast (congrArg (Taken m heap₂ (r 10)) (List.append_nil _).symm) (before.trans two_)
    · rv_run code
      rw [eq]
      rv_call leads_write (n := n) ‹_› cover keep with q₃ heap₃ third ⟨_, three_⟩
      rv_run code
      rv_run code
      rv_return
      refine cast (congrArg (Taken m heap₃ (r 10)) ?_) ((before.trans two_).trans three_)
      refine congrArg _ (slice_changes (qs := [(r 2 - 1216#64, 1216), (r 10, 104)]) ?_ ?_) <;>
        region

end BtcLean.Impl.ISA.RV64.CoreSha256
