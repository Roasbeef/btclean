import BtcLean.Impl.ISA.RV64.KeyPathCarry
import BtcLean.Impl.ISA.RV64.LeafModelCoins
import BtcLean.Impl.ISA.RV64.LeafModelGiven
import BtcLean.Impl.ISA.RV64.LoopSteps
import BtcLean.Impl.ISA.RV64.ModelPrices
import BtcLean.Impl.ISA.RV64.ModelTapCode
import BtcLean.Impl.ISA.RV64.TapscriptRuns

/-!
  # The premises of the tapscript opcodes hold together on RV64

  Checked claims:
  * The example meets every premise of the proofs of the tapscript opcodes, for
    every leaf script of at most 10000 bytes, with an annex and without one.
  * Hence each opcode of the example does what the Script rule says.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Handler (TimeGiven)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.RV64.Runtime (library)
open BtcLean.Impl.ISA.RV64.Taproot (CallTools checkCost)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Sighash (ScriptPathExtension)

variable {P : Path} {spend : SpendContext} {I : Word → Prop} {m : Memory}

/-- What one service of the signature check takes from the heap at most. -/
def service : Nat := Runtime.fare 20000

/-- The premises of the opcodes for the leaf script. -/
noncomputable abbrev Path.core (P : Path) (spend : SpendContext) : Job :=
  (P.job spend fee 0x2000).core

/-- The premises hold in every memory that agrees with the example on the inputs. -/
private theorem given_now (l : P.Fits) (s : P.Spends spend)
    (same : ∀ x, leafGranted x → I x ∧ m x = P.memory x) :
    LeafGiven permissions I m (spot 0) Path.tap spend P.annex P.leaf 20000 :=
  (leaf_given l (leaf_based l s) fun a here => by have := l.annex a here; omega).steady same

/-- So does the scene. -/
private theorem scene_now (l : P.Fits) (same : ∀ x, leafGranted x → I x ∧ m x = P.memory x)
    (x : Word) (h : given x) : I x ∧ m x = P.scene.start x :=
  ⟨(same x (.inl h)).1, (same x (.inl h)).2.trans (leaf_same l h)⟩

/-- The heap for one signature check. -/
private theorem leaf_price (ext : ScriptPathExtension) (annex : Option (List UInt8)) :
    arena.strict.charge 24 + checkCost arena.strict service ext annex + arena.strict.charge 9 ≤
      inner := by
  have few : (Taproot.leafChoices 0 0 ext annex).length ≤ 2 := by
    cases annex <;> simp [Taproot.leafChoices, Taproot.annexChoice]
  have cost := Nat.mul_le_mul_left (Taproot.annexCost arena.strict service) few
  simp only [checkCost, Taproot.buildCost, Taproot.parseCost, Taproot.scriptCost,
    Taproot.totalCost, Taproot.annexCost, Taproot.bodyCost, charge_eq, service, Runtime.fare,
    inner] at cost ⊢
  omega

/-- The premises that all scripts share. -/
theorem leaf_opcodes (l : P.Fits) (s : P.Spends spend) :
    OpcodeNeeds (P.core spend) (library arena) spend 0x1000 32 inner where
  image _ _ extra := (loop_image l.scene).steady (scene_now l extra)
  calls := loop_library
  times _ _ extra := by
    have h := given_now l s extra
    have one := h.hash 0
    have held := h.fields.field 0 8 (by decide)
    rw [BitVec.add_assoc, show (72 : Word) + word 0 = 72 by decide] at held
    exact ⟨one.tx, one.lined, h.body, held, one.index, ⟨rfl, rfl⟩⟩
  write := engine_span.2
  data := ⟨by decide, fun _ low _ => readable_pos (Nat.lt_of_lt_of_le (by decide) low)⟩
  fees := fees.shorter l.script
  deep := by
    change 1064 ≤ 0x2000 - 176 ∧ 304 + 0x1000 ≤ 0x2000 - 176
    decide

/-- The premises of the signature opcodes. -/
theorem leaf_signatures (l : P.Fits) (s : P.Spends spend) :
    TapscriptNeeds ((P.core spend).plain inner) (library arena) spend P.annex P.leaf 0x1400 0x1000
      service 20000 where
  version := rfl
  checker := rfl
  texts I m extra := by
    have more {t : Word × Array (BitVec 8)} (mem : t ∈ code) : Linked permissions I m t :=
      WitnessVerify.linkedMore (linked l.scene mem) (fun x h => (scene_now l extra x h).1)
        fun x h => (scene_now l extra x h).2
    exact ⟨more (check_texts _ (List.mem_append_right _ (.head _))),
      more (check_texts _ (List.mem_append_left _ (.head _)))⟩
  leaf _ _ extra := given_now l s extra
  calls I m extra := by
    have sub := fun x h => (scene_now (I := I) (m := m) l extra x h).1
    have same := fun x h => (scene_now (I := I) (m := m) l extra x h).2
    have tools := leaf_tools l.scene (depth := 0x1000) (fee := service) (most := 20000) le_rfl
      le_rfl (by decide)
    exact ⟨tools.build.carry sub same (by decide), fun t mem =>
      WitnessVerify.linkedMore (tools.texts t mem) sub same⟩
  cache I m extra := .none Runtime.schnorr (by
    have h := (leaf_based l s).fields.field 16 8 (by decide)
    rw [BitVec.add_assoc, show (72 : Word) + word 16 = 88 by decide] at h
    exact (Taproot.read_kept (fun x mem => (extra x mem.2).2) h).trans (leaf_nocache l))
  null := fun h => h rfl
  cached m room := GoBump.strict_cached usable.1 (by
    have : 0 < arena.strict.charge 24 := by decide
    exact this.trans_le room)
  deep := by
    change 8 ≤ 0x1000 ∧ 0x1000 + 568 ≤ 0x1400 ∧ 1056 + 0x1400 ≤ 0x2000 - 176 - 48
    decide
  empty := by
    change arena.strict.charge 24 + arena.strict.charge 1 ≤ inner ∧
      2 * arena.strict.charge 24 + arena.strict.charge 9 ≤ inner
    decide
  price ext := by
    have price := leaf_price ext P.annex
    have less : arena.strict.charge 1 ≤ arena.strict.charge 9 := by decide
    change checkCost arena.strict service ext P.annex + arena.strict.charge 1 ≤ inner + 0 ∧
      arena.strict.charge 24 + checkCost arena.strict service ext P.annex +
        arena.strict.charge 9 ≤ inner + 0
    omega

/-- Each opcode of the leaf script does what the Script rule says. -/
theorem leaf_obligations (l : P.Fits) (s : P.Spends spend) :
    Obligations (P.core spend) (library arena) :=
  (leaf_opcodes l s).tapscript (leaf_signatures l s)

end BtcLean.Impl.ISA.RV64.Model
