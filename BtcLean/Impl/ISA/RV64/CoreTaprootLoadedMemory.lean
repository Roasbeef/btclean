import BtcLean.Impl.ISA.RV64.CoreScriptHashLoadedSpend
import BtcLean.Impl.ISA.RV64.CoreTaprootCommitting
import BtcLean.Impl.ISA.RV64.CoreTapscriptScan

/-!
  # The code of the Taproot rules in the RV64 memory

  Checked claims:
  * The functions for Schnorr signatures, for the commitment and for
    OP_SUCCESS are mapped and can be executed.
  * The four hash contexts for the Taproot tags have absorbed the prefixes of
    their tags.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.Bip341 (tagPrefix)
open BtcLean.Impl.ISA.Core.Sha (Buffered)
open BtcLean.Impl.ISA.Core.TaprootLoader (tagSegment tagSegment_buffered)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open CoreTaproot (Committing commitCodes)

set_option maxRecDepth 65536

variable {H : Heap (Data permissions)} {m : Memory} {empty : Bool} {sig pk : List UInt8}
  {a : Word} {tag : String} {j : Nat} {code : Array (BitVec 8)}

/-- A listed function is mapped and can be executed. -/
private theorem linkedCode (small : pk.length ≤ 10000)
    (listed : (parts empty pk)[j]? = some (.image a code)) (mem : (a, code) ∈ codes)
    (ok : a.toNat % 2 = 0 ∧ 0x60000 ≤ a.toNat ∧ a.toNat + code.size ≤ 0x1000000) :
    Mapped a code (memory m empty sig pk) ∧ TextAccess permissions a code.size :=
  ⟨image small listed (by
    refine ⟨by omega, .inr (by omega), .inl (by omega)⟩), executable mem ok⟩

/-- The services that hash and copy. -/
theorem hashServices (small : pk.length ≤ 10000) (k : CoreSha.Service) :
    Mapped k.base k.code (memory m empty sig pk) ∧ TextAccess permissions k.base k.code.size := by
  have listed : (parts empty pk)[imageIndex k.base]? = some (.image k.base k.code) := by
    cases k <;> rfl
  refine linkedCode small listed ?_ ?_
  · cases k <;> simp [codes, CoreSha.Service.base, CoreSha.Service.code, CoreSpend.Code.base,
      CoreSpend.Code.image]
  · cases k <;> decide +kernel

/-- The functions of the Schnorr check. -/
theorem schnorrCode (small : pk.length ≤ 10000) :
    CheckSchnorr.Texts permissions (memory m empty sig pk) := by
  refine ⟨?_, hashServices small⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨linkedCode (j := imageIndex coreRV64CheckSchnorrSignatureBase) small rfl
      (by simp [codes]) (by decide +kernel),
    linkedCode (j := imageIndex coreRV64SignatureHashSchnorrBase) small rfl
      (by simp [codes]) (by decide +kernel),
    linkedCode (j := imageIndex coreRV64XOnlyPubKeyCtorBase) small rfl
      (by simp [codes]) (by decide +kernel),
    linkedCode (j := imageIndex coreRV64XOnlyVerifySchnorrBase) small rfl
      (by simp [codes]) (by decide +kernel)⟩

/-- The functions of the commitment check. -/
theorem commitCode (small : pk.length ≤ 10000) :
    Hasher.Texts commitCodes permissions (memory m empty sig pk) := by
  refine ⟨?_, hashServices small⟩
  simp only [commitCodes, CoreTapRoot.codes, CoreTapCheck.codes, List.cons_append,
    List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  exact ⟨linkedCode (j := imageIndex coreRV64ComputeTapleafHashBase) small rfl
      (by simp [codes]) (by decide +kernel),
    linkedCode (j := imageIndex coreRV64ComputeTaprootMerkleRootBase) small rfl
      (by simp [codes]) (by decide +kernel),
    linkedCode (j := imageIndex coreRV64ComputeTapbranchHashBase) small rfl
      (by simp [codes]) (by decide +kernel),
    linkedCode (j := imageIndex coreRV64MemcmpPLTBase) small rfl
      (by simp [codes]) (by decide +kernel),
    linkedCode (j := imageIndex coreRV64XOnlyCheckTapTweakBase) small rfl
      (by simp [codes]) (by decide +kernel),
    linkedCode (j := imageIndex coreRV64ComputeTapTweakHashBase) small rfl
      (by simp [codes]) (by decide +kernel)⟩

/-- The functions of libsecp256k1 for x-only keys and their context. -/
theorem xonlyCode (small : pk.length ≤ 10000) :
    XOnly.Linked permissions (memory m empty sig pk) where
  code k := by
    have listed : (parts empty pk)[imageIndex k.base]? = some (.image k.base k.code) := by
      cases k <;> rfl
    refine linkedCode small listed ?_ ?_
    · cases k <;> simp [codes, XOnly.Service.base, XOnly.Service.code]
    · cases k <;> decide +kernel
  got := field (j := imageIndex coreRV64SecpContextGOTBase) small rfl (by decide)
  gotRead := readable (by decide)
  slot := field (j := imageIndex coreRV64SecpContextSlotBase) small rfl (by decide)
  slotRead := readable (by decide)
  context := image (j := imageIndex coreRV64SecpContextBase) small rfl (by decide +kernel)
  contextRead := readable (by decide +kernel)

/-- A listed hash context has absorbed the prefix of its tag. -/
theorem tagged (small : pk.length ≤ 10000)
    (listed : (parts empty pk)[j]? = some (tagSegment a tag))
    (place : 0x16000 ≤ a.toNat ∧ a.toNat + 104 ≤ 0x3500000) :
    Buffered (memory m empty sig pk) a (tagPrefix tag) :=
  tagSegment_buffered fun i lt => by
    have gap := Core.SplitScript.apart (a := a) (n := 104) ⟨by omega, .inr (by omega)⟩
    have at_ : (a + word i).toNat = a.toNat + i := by
      rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    refine (Core.LongUnlock.kept ⟨?_, .inr ?_, .inl ?_⟩).trans
      (((Core.SplitScript.frame _ _).byte gap lt).trans
        (Segment.installedWith (ordered small) (Segment.listed listed) i lt)) <;>
    · rw [at_]
      omega

/-- The test for OP_SUCCESS and its constant. -/
theorem tapCode (small : pk.length ≤ 10000) (held : Reserved H (memory m empty sig pk)) :
    CoreTapscript.TapLinked permissions H stack (memory m empty sig pk) where
  test := linkedCode (j := imageIndex coreRV64IsOpSuccessBase) small rfl (by simp [codes])
    (by decide +kernel)
  bits := number (j := imageIndex opSuccessBits) held small rfl (by decide) (by decide)

/-- The code and the hash contexts of the commitment check. -/
theorem committing (small : pk.length ≤ 10000) (held : Reserved H (memory m empty sig pk)) :
    Committing permissions H stack (memory m empty sig pk) where
  texts := commitCode small
  leafArea := foreign held (readable (by decide)) (by decide) (by decide)
  leaf := tagged (j := imageIndex coreRV64HasherTapLeaf) small rfl (by decide)
  branchArea := foreign held (readable (by decide)) (by decide) (by decide)
  branch := tagged (j := imageIndex coreRV64HasherTapBranch) small rfl (by decide)
  tweakArea := foreign held (readable (by decide)) (by decide) (by decide)
  tweak := tagged (j := imageIndex coreRV64HasherTapTweak) small rfl (by decide)

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
