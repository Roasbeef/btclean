import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSpill

/-!
  # The x86-64 variable writer after its count

  Checked claims:
  * The original script slice survives the complete CompactSize transaction.
  * Every private stack appends the measured count before the payload.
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

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

variable {src cap : Word}

/-- The variable writer at its count continuation has the exact saved
slice and the preceding stream extended by only its length prefix. -/
structure VariableCounted (link src cap : Word) (n : Nat) (prior : List UInt8)
    (fs : Word) (v : State) : Prop where
  /-- The CompactSize writer has reached its link. -/
  pc : v.pc = btcdAMD64WriteVarBytesBufBase + 61
  /-- The caller's stack, BP, thread, TLS and zero vector are restored. -/
  caller : v.regs 4 = variableSP ∧ v.regs 5 = variableSP + 56 ∧ v.regs 14 = 0x6000 ∧
    v.fsBase = fs ∧ v.regs 46 = 0 ∧ v.regs 47 = 0
  /-- Both error words are zero. -/
  result : v.regs 0 = 0 ∧ v.regs 3 = 0
  /-- The stored slice and both caller words survive. -/
  slots : VariableSlots v.mem link src cap n
  /-- The encoded length is the only addition to the preceding bytes. -/
  ready : WireWriter v.mem (prior ++ CompactSize.encode (UInt64.ofNat n))

/-- The script writer delivers its measured length first. -/
def VariablePrefix (link src cap : Word) (n : Nat) (prior : List UInt8)
    (scratch : Memory) (s v : State) : Prop :=
  ∃ u, VariableRequest link src cap n prior s u ∧
    CompactUpdate scratch prior lengthSP (btcdAMD64WriteVarBytesBufBase + 61) n u v

/-- The nested count call preserves the caller's original slice and
outer saves under every scratch choice, across all three count widths. -/
theorem VariableEntry.prefix (entry : VariableEntry link src cap n s)
    (ready : WireWriter s.mem prior) (small : n < 2 ^ 32) (fits : prior.length + 9 < 2 ^ 64)
    (scratch : Memory) :
    ∃ v, VariablePrefix link src cap n prior scratch s v ∧
      WireFrame s.mem v.mem (wireInputSP + 72).toNat ∧
      VariableCounted link src cap n prior s.fsBase v := by
  obtain ⟨u, ask⟩ := entry.spill ready small
  obtain ⟨v, result⟩ := ask.count.transmit ask.ready fits scratch
  obtain ⟨pc, top, bp, g, tls, low, high, ok⟩ := result.returned
  exact ⟨v, ⟨u, ask, result⟩, ask.frame.trans (result.frame.restrict (by decide)), pc,
    ⟨top, bp.trans ask.caller.1, g, tls.trans ask.caller.2,
      low, high⟩, ok, ask.slots.keep result.frame (by decide),
    result.writer⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
