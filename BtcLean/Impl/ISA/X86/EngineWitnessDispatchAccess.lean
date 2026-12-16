import BtcLean.Impl.ISA.Spend.KeySpace
import BtcLean.Impl.ISA.X86.EngineWitnessDispatchArgs

/-!
  # Measured readable slices at the verification call

  Checked claims:
  * The checked request carries all three input lengths within
    their capacities and readable spans.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.RV64.EngineWitness (low)
variable {o j l z result out dest : State} {link : Word} {bytes : List UInt8}


variable {h : List UInt8} {q r : State}

/-- Each of the three incoming byte slices fits its real capacity
and is readable under the original permissions. -/
def CryptoAccess (f : State) : Prop :=
  (f.regs 3).toNat ≤ (f.regs 1).toNat ∧ (f.regs 6).toNat ≤ (f.regs 8).toNat ∧
  f.regs 10 = 32 ∧ f.regs 11 = 32 ∧
  UserSpan permissions.readable (f.regs 0) (f.regs 3).toNat ∧
  UserSpan permissions.readable (f.regs 7) (f.regs 6).toNat ∧
  UserSpan permissions.readable (f.regs 9) 32

/-- The bytewise parser and the actual table count determine the
capacity of the second argument. -/
theorem ParserEntry.keyFits (entry : ParserEntry m body i sig h signature key s v out)
    (unlock : PushSequence sig [signature, key]) :
    (out.regs 3).toNat ≤ (out.regs 1).toNat := by
  obtain ⟨_, _, _, _, _, _, _, capacity, _⟩ := entry.path.2.1
  obtain ⟨_, _, cap, _⟩ := entry.context.call.words
  rw [entry.keyBytes.1, capacity, cap]
  exact unlock.keySpace

/-- All saves and links lie below the original signature checker. -/
theorem CryptoAt.frame (crypto : CryptoAt d e f) (route : SelectorAt d e) :
    Framed d.mem f.mem ecdsaSP 120 := by
  intro x n gap
  rw [crypto.mem, route.mem]
  erw [(gap.storeField 0 8 (by decide)).read_store, (gap.storeField 80 8 (by decide)).read_store,
    (gap.storeField 88 8 (by decide)).read_store, (gap.storeField 112 8 (by decide)).read_store]

/-- Loading the same three slices after both calls yields the exact
operands read from the record. -/
def CryptoReadback (d f : State) : Prop :=
  ShaReply.argument f.mem (f.regs 0) (f.regs 3) = TxRead.slice d.mem (d.regs 3 + 8) ∧
  ShaReply.argument f.mem (f.regs 7) (f.regs 6) = TxRead.slice d.mem (d.regs 3 + 32) ∧
  ShaReply.argument f.mem (f.regs 9) (f.regs 10) = TxRead.slice d.mem (d.regs 3 + 80)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
