import BtcLean.Impl.ISA.X86.VerifyUnlockScanSelected

/-!
  # Finishing the selected input and all following inputs

  The selected script returns to the same sequence writer as
  the unselected inputs. The tail may contain zero or more records.

  Checked claims:
  * The signing input contributes its own sequence. All later
    records omit the script and run up to the output stage.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

variable {size : hash.length = 20} {work : Nat → Fin 4 → Memory}

/-- The signing script writes its own length and payload before the
original sequence. The later input interval starts at the returned state. -/
def SelectedTail (body : TxBody) (i : Nat) (input : TxIn) (hash signature : List UInt8)
    (size : hash.length = 20) (s out : State) (work : Nat → Fin 4 → Memory) (extra : Memory) :
    Prop :=
  let bytes := pointChunk (inputBytes body i hash signature size i) input
  let code := Spend.keyHashCode hash signature
  ∃ afterScript afterInput, ScriptWrites s afterScript i bytes code (work i 2) extra ∧
    SequencePath body afterScript afterInput i (scriptChunk bytes code) input (work i 3) ∧
    OtherInputs body i hash signature size work (i + 1) afterInput body.inputs.val.length out

/-- The selected outpoint feeds both scans and its original sequence.
The following records then reach the output stage with the full input prefix. -/
theorem SelectedPoint.finishInputs
    (h : SelectedPoint body i coin input hash signature size s y work) (extra : Memory) :
    ∃ out, SelectedTail body i input hash signature size y out work extra ∧
      out.pc = coreAMD64SignatureHashBase + 960 ∧
      InputCursor body i coin hash signature body.inputs.val.length
        (inputBytes body i hash signature size body.inputs.val.length) out := by
  let prefixBytes := inputBytes body i hash signature size i
  have fit : (pointChunk prefixBytes input).length ≤ 2 ^ 22 + 36 := by
    have lim : prefixBytes.length ≤ 2 ^ 22 :=
      Spend.SerializerInputs.bound h.live.source.limits size i
    rw [pointChunk, List.length_append, List.length_append, input.prevout.txid.property,
      show (Codec.encode input.prevout.vout).length = 4 from rfl]
    omega
  obtain ⟨afterScript, run, atRecord, live⟩ :=
    h.live.writeScript h.pc h.offset fit (work i 2) extra
  have valid := h.live.source.valid
  have eq : body.inputs.val[i] = input :=
    Option.some.inj ((List.getElem?_eq_getElem valid).symm.trans h.selected)
  have equal := inputBytes_selected (signature := signature) valid size
  dsimp only at equal
  rw [eq] at equal
  obtain ⟨afterInput, last, ready⟩ :=
    live.finishInput size valid run.site atRecord (by rw [eq]; exact equal.symm) (work i 3)
  rw [eq] at last
  have site : afterInput.pc = inputSite body (i + 1) := by
    obtain ⟨_, _, _, position, _⟩ := last
    exact position
  obtain ⟨out, tail, pc, finalState⟩ := ready.walk size site valid le_rfl
    (fun _ lower _ => by omega) work
  rw [inputSite, ite_eq_right (Nat.lt_irrefl _)] at pc
  exact ⟨out, ⟨afterScript, afterInput, run, last, tail⟩, pc, finalState⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
