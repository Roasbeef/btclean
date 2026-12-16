import BtcLean.Impl.ISA.X86.EvalLegacyModeAgain
import BtcLean.Impl.ISA.X86.VerifyUnlockModeRecord
import BtcLean.Impl.ISA.X86.VerifyUnlockModeZero

/-!
  # Two input loop entries for ordinary signing

  The zero-sequence return reloads the input vector on its own back edge.
  The original-sequence return instead reaches the ordinary loop header.

  Checked claims:
  * The zero branch reaches a valid next position or the final output decision.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash hiding inputCount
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

variable {method : UInt8}

open BtcLean.Script.Sighash (anyoneCanPay isSingle isNone)
open Core.Legacy (inputCount inputSource selectedInput inputSource_selected inputSource_valid)
variable {work : Fin 5 → Memory} {x : TxIn}

/-- A live nonterminal state either reaches the loop header or
already holds the full vector pointer at the direct back edge. -/
def InputStartAt (method : UInt8) (s : State) : Prop :=
  s.pc = coreAMD64SignatureHashBase + 324 ∨
    (¬anyoneCanPay method.toUInt32 ∧ s.pc = coreAMD64SignatureHashBase + 640 ∧
      s.regs 0 = 0x2500000)

/-- Before exhaustion either input entry is allowed. The terminal state
is exactly the output count decision. -/
def InputAt (body : TxBody) (j : Nat) (method : UInt8) (s : State) : Prop :=
  if j < inputCount body method.toUInt32 then InputStartAt method s
  else s.pc = coreAMD64SignatureHashBase + 960

/-- The original-sequence branch always returns to the header or exits. -/
theorem InputAt.ofSite {k : Nat} (h : s.pc = modeSite body method k) :
    InputAt body k method s := by
  unfold modeSite at h
  unfold InputAt
  split_ifs at *
  · exact Or.inl h
  exact h

/-- After a cleared sequence, the live branch loads the original
vector before going straight to the next row. Equality exits instead. -/
theorem ModeCursor.zeroBack (h : ModeCursor method body i coin hash signature j bytes s)
    (pc : s.pc = coreAMD64SignatureHashBase + 830)
    (full : ¬anyoneCanPay method.toUInt32)
    (active : j < body.inputs.val.length) :
    ∃ y, CheckedTrace permissions s y ∧ InputAt body (j + 1) method y ∧ y.mem = s.mem ∧
      ModeCursor method body i coin hash signature (j + 1) bytes y := by
  obtain ⟨top, arg, idx, script, ctx, fs, df⟩ := h.regs
  have index : s.regs 14 + 1 = word (j + 1) := by
    rw [idx, word, word, BitVec.ofNat_add]
    rfl
  have count := h.count
  rw [inputCount, ite_eq_right full] at count
  obtain ⟨_, y, path, dst, tls, mem, vector, rsp, txPtr, r14, bx, r13⟩ :=
    zeroSequenceBack (f := s.flags) (fs := s.fsBase) h.source.text.1 h.source.text.2
      top index (by rw [arg]; exact readable (by decide)) count active
      h.source.limits.inputs (readable (by decide))
  rw [← pc] at path
  have trace : CheckedTrace permissions s y := path
  refine ⟨y, trace, ?_, mem, h.after (by rw [mem]; exact .refl _)
    ⟨rsp, txPtr.trans arg, r14, bx.trans script, r13.trans ctx, tls.trans fs,
      trace.direction.trans df⟩ (by rw [mem]; exact h.stream)⟩
  rw [InputAt, inputCount, ite_eq_right full]
  split
  · rename_i more
    rw [ite_eq_left more] at dst
    exact .inr ⟨full, dst, by rw [vector more, arg, h.source.fields.2.inputStart]⟩
  rename_i done
  exact dst.trans (ite_eq_right done)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
