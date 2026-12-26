import BtcLean.Impl.ISA.X86.LoopImage
import BtcLean.Impl.ISA.X86.ModelKey

/-!
  # The example memory holds the code of btcd's whole script loop on x86-64

  Checked claims:
  * The example memory holds the code and the constants of the loop and of every
    opcode, for every transaction that fits.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Serialize
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word RecordsMapped amdData names_amd64)
open BtcLean.Impl.ISA.X86.Loop (LoopImage loopTexts loopTables)
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)

set_option maxRecDepth 65536

variable {body : TxBody} {i : Nat} {input : TxIn} {sig pk : List UInt8}

/-- Every function of the loop is in the example. -/
private theorem texts_sub : ∀ t ∈ loopTexts, t ∈ code := by
  unfold loopTexts
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  simp only [code, engine, hashing, others, List.mem_append, List.mem_cons, true_or, or_true,
    and_true]

/-- The example memory holds the opcode table. -/
private theorem rows (l : Fits body i input sig pk) :
    RecordsMapped btcdAMD64OpcodesBase btcdAMD64Opcodes (start body i input sig pk) := by
  intro n hn j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h := loaded l (seg := .table btcdAMD64OpcodesBase btcdAMD64Opcodes)
    (field_mem (.tail _ (.head _))) (n * 32 + j)
    (show n * 32 + j < btcdAMD64Opcodes.size * 32 by omega)
  dsimp only [RV64.EngineWitness.Segment.table] at h
  rwa [show (n * 32 + j) / 32 = n by omega, show (n * 32 + j) % 32 = j by omega] at h

/-- The example memory holds the whole program. The inputs are only its bytes. -/
theorem loop_image_root (l : Fits body i input sig pk) :
    LoopImage permissions Rooted (start body i input sig pk) where
  signing := { image_root l with
    opcode := fun t mem => linked_root l (t := t) (by
      have mem' : t ∈ multisig := mem
      simp only [code, List.mem_append, mem', or_true, true_or])
    descriptors := fun t mem => constant_root l (t := t) (by
      simp only [Multisig.tables, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> simp [data, constants]) }
  codes t mem := linked_root l (texts_sub t mem)
  tables t mem := constant_root l (by
    simp only [loopTables, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [data, constants, OpCheckSig.tables, GoElement.base, GoElement.image, GoType.base,
        GoType.image])
  names := names_amd64 (rows l)
  data := ⟨by decide, fun x low high => ⟨Nat.le_trans (by decide) low, high.trans (by decide)⟩⟩

/-- The same with all bytes that never change as inputs. -/
theorem loop_image (l : Fits body i input sig pk) :
    LoopImage permissions (Lasting live old) (start body i input sig pk) :=
  (loop_image_root l).steady fun _ h => ⟨rooted_lasting h, rfl⟩

end BtcLean.Impl.ISA.X86.Model
