import BtcLean.Impl.ISA.Core.Bip143.OutputBytes
import BtcLean.Impl.ISA.X86.CoreSha256.Count

/-!
  # Core's output serializer on x86-64

  The function writes an amount, a script length and the script to a hash
  object. A short script is stored in the script object, a longer one behind
  a pointer.

  Checked claims:
  * `leads_output`: afterwards the object took in the encoding of the output.
-/

namespace BtcLean.Impl.ISA.X86.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Bip143 (scriptLength scriptData outputBytes)
open BtcLean.Impl.ISA.Core.Sha
open BtcLean.Serialize
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m heap : Memory} {r : Nat → Word}
  {f : Flags}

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
/-- `SerializeMany` writes the amount in RSI and the script at RDX to the object
at RDI. -/
theorem leads_output (prog : Program p fs m) (cover : lib.Covers (helpers p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 1208#64, 1208)) (top : Shown (reads p) 8 (r 4, 8))
    (ctx : Owned (reads p) (writes p) 1 (r 7, 104)) (obj : Shown (reads p) 1 (r 2, 32))
    (data : Shown (reads p) 1 (scriptData m (r 2), scriptLength m (r 2)))
    (one : Apart (r 4 - 1208#64, 1216) (r 7, 104)) (two : Apart (r 4 - 1208#64, 1216) (r 2, 32))
    (three : Apart (r 4 - 1208#64, 1216) (scriptData m (r 2), scriptLength m (r 2)))
    (four : Apart (r 7, 104) (r 2, 32))
    (five : Apart (r 7, 104) (scriptData m (r 2), scriptLength m (r 2))) :
    Leads p lib ⟨coreAMD64OutputWriterBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64OutputWriterBase, r, f, m, fs⟩
        [(r 7, 104), (r 4 - 1208#64, 1208)] fun _ heap =>
          Taken m heap (r 7) (outputBytes m (r 6) (r 2))) := by
  have code := prog.methods .output
  obtain ⟨guard, guardFixed⟩ := (⟨prog.guard, prog.guardFixed⟩ : _ ∧ _)
  x_run code
  x_call leads_write (n := 8) ‹_› cover keep with q₁ heap₁ first ⟨_, one_⟩
  x_run code
  have before : Taken m heap₁ (r 7) (Codec.encode (UInt64.ofBitVec (r 6))) := by
    refine cast (congrArg (Taken m heap₁ (r 7)) ?_)
      (((Taken.none m (r 7)).elsewhere (qs := [(r 4 - 1208#64, 1208)]) ?_ ?_).trans one_)
    · exact SerializerWord.read64 (by simp only [readMemory])
    · region
    · region
  have before := before.elsewhere (qs := [(r 4 - 1208#64, 1208)])
    (out := Btcd.RiscV.storeLE 8 heap₁ (r 4 + 18446744073709551568#64) 8590466#64)
    (by region) (by region)
  have few := four_lt m (r 2 + 28#64)
  generalize hx : readLE m (r 2 + 28#64) 4 = x at few ⊢
  have narrow : (x.setWidth 32).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt few]
  simp only [narrow]
  by_cases h : x.toNat ≤ 28
  · obtain ⟨len, at_⟩ := inside hx h
    rw [parts len at_ few]
    rw [len, at_] at data three five
    clear len at_
    obtain ⟨n, hn⟩ : ∃ n, x.toNat = n := ⟨_, rfl⟩
    have value : x = BitVec.ofNat 64 n := by rw [← hn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hn] at narrow few h data three five ⊢
    rw [ite_eq_right (Nat.not_lt.mpr h)]
    x_call leads_count ‹_› cover keep with q₂ heap₂ second two_
    rename_i two_
    rw [value] at two_
    x_run code
    simp only [narrow]
    refine leads_branch (fun h' => absurd h (Nat.not_le.mpr h')) fun h' => ?_
    have wide : (x.setWidth 32).setWidth 64 = BitVec.ofNat 64 n := by
      bv_omega
    x_run code
    simp only [wide]
    refine leads_branch (fun h' => ?_) fun h' => ?_
    · obtain rfl : n = 0 := by bv_omega
      x_run code
      x_run code
      x_return
      exact cast (congrArg (Taken m heap₂ (r 7)) (List.append_nil _).symm) (before.trans two_)
    · have same : ((BitVec.ofNat 64 n).setWidth 32).setWidth 64 = BitVec.ofNat 64 n := by bv_omega
      x_run code
      simp only [same]
      x_call leads_write (n := n) ‹_› cover keep with q₃ heap₃ third ⟨_, three_⟩
      x_run code
      x_run code
      x_return
      refine cast (congrArg (Taken m heap₃ (r 7)) ?_) (((before.trans two_).elsewhere
        (qs := [(r 4 - 1208#64, 1208)]) ?_ ?_).trans three_)
      rotate_left
      · region
      · region
      refine congrArg _ (slice_changes (qs := [(r 4 - 1208#64, 1208), (r 7, 104)]) ?_ ?_) <;>
        region
  · obtain ⟨len, at_⟩ := behind hx h
    rw [parts len at_ (by omega)]
    rw [len, at_] at data three five
    clear len at_
    obtain ⟨n, hn⟩ : ∃ n, x.toNat - 29 = n := ⟨_, rfl⟩
    have value : ((x + 18446744073709551587#64).setWidth 32).setWidth 64 = BitVec.ofNat 64 n := by
      bv_omega
    rw [hn] at data three five ⊢
    simp only [value]
    rw [ite_eq_left (Nat.lt_of_not_le h)]
    x_call leads_count ‹_› cover keep with q₂ heap₂ second two_
    rename_i two_
    x_run code
    simp only [narrow]
    refine leads_branch (fun h' => ?_) fun h' => absurd (Nat.lt_of_not_le h) h'
    have wide : (x.setWidth 32 - 29#32).setWidth 64 = BitVec.ofNat 64 n := by
      bv_omega
    x_run code
    simp only [wide]
    refine leads_branch (fun h' => ?_) fun h' => ?_
    · obtain rfl : n = 0 := by bv_omega
      x_run code
      x_run code
      x_return
      exact cast (congrArg (Taken m heap₂ (r 7)) (List.append_nil _).symm) (before.trans two_)
    · have same : ((BitVec.ofNat 64 n).setWidth 32).setWidth 64 = BitVec.ofNat 64 n := by bv_omega
      x_run code
      simp only [same]
      x_call leads_write (n := n) ‹_› cover keep with q₃ heap₃ third ⟨_, three_⟩
      x_run code
      x_run code
      x_return
      refine cast (congrArg (Taken m heap₃ (r 7)) ?_) (((before.trans two_).elsewhere
        (qs := [(r 4 - 1208#64, 1208)]) ?_ ?_).trans three_)
      rotate_left
      · region
      · region
      refine congrArg _ (slice_changes (qs := [(r 4 - 1208#64, 1208), (r 7, 104)]) ?_ ?_) <;>
        region

end BtcLean.Impl.ISA.X86.CoreSha256
