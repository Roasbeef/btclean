import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.RV64.LoopRedeemCode

/-!
  # The code that decides on a tapscript before it runs on RV64

  verifyWitnessProgram looks for an OP_SUCCESS opcode in a tapscript and checks
  that the script parses. Both checks use the tokenizer and the opcode tables,
  and a malformed script takes memory for an error.

  Checked claims:
  * The parts serve every later memory with the same inputs, also with more
    inputs.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Loop (RedeemCode)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The code, the tables and the cost of an error. -/
structure LeafCode (p : Permissions) (lib : Library) (H : GoHeap) (g : Word) (I : Word → Prop)
    (start : Memory) (fee : Nat) : Prop where
  /-- The parser of a script with its tables. -/
  code : ∀ (J : Word → Prop) (m : Memory) (vm main : Word), (∀ x, I x → J x) →
    (∀ x, I x → m x = start x) → RedeemCode ⟨p, H, g, J, m, vm, main, 1003⟩ lib
  /-- ScriptHasOpSuccess. -/
  scan : Linked p I start (btcdRV64ScanBase, btcdRV64Scan)
  /-- The flags of the success opcodes can be read. -/
  flags : Span p.readable btcdRV64SuccessBase 256
  /-- An error takes at most this much memory. -/
  pay : ∀ n ≤ 128, H.charge n + H.charge 24 ≤ fee

variable {p : Permissions} {lib : Library} {H : GoHeap} {g : Word} {I J : Word → Prop}
  {start m : Memory} {fee : Nat}

/-- The parts serve a later memory with more inputs. -/
theorem LeafCode.carry (h : LeafCode p lib H g I start fee) (sub : ∀ x, I x → J x)
    (same : ∀ x, I x → m x = start x) : LeafCode p lib H g J m fee where
  code K heap vm main wide keep := h.code K heap vm main (fun x mem => wide x (sub x mem))
    fun x mem => (keep x (sub x mem)).trans (same x mem)
  scan := ⟨h.scan.1, h.scan.2.1.mono sub, fun i hi =>
    (same _ (h.scan.2.1.2 i hi)).trans (h.scan.2.2 i hi)⟩
  flags := h.flags
  pay := h.pay

end BtcLean.Impl.ISA.RV64.WitnessTree
