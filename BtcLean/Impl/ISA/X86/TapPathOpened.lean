import BtcLean.Impl.ISA.LoopWitnessHeld
import BtcLean.Impl.ISA.X86.LoopSpend

/-!
  # The engine for a Taproot output on x86-64

  Checked claims:
  * With the Taproot rule btcd has the Taproot bit in the flags of the engine.
  * The consensus flags have no bit that rejects unknown leaf versions or
    OP_SUCCESS opcodes.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTap

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop (WitnessHeld)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (SpendGiven)
open BtcLean.Script (SpendContext)

/-- The engine at `vm` holds the spend `ctx` of a Taproot output with the key `key`, and its
fields up to the hash cache are inputs. The slice of the key has the capacity `cap`. -/
structure TapOpened (p : Permissions) (ctx : SpendContext) (flags : Script.Flags)
    (vm prog cap wit : Word) (key : List UInt8) (items : List Item) (room : Nat)
    (I : Word → Prop) (m : Memory) (sc : Word := 0) : Prop where
  /-- The transaction, and the signature cache `sc`. -/
  spend : SpendGiven p ctx vm I m 0 sc
  /-- The witness and the bytes of the program. -/
  input : WitnessHeld p vm ctx.index prog key wit items room I m
  /-- The fields of the engine for the program, with the version one. -/
  names : readLE m (vm + 384) 8 = 1 ∧ readLE m (vm + 392) 8 = prog ∧
    readLE m (vm + 400) 8 = word key.length ∧ readLE m (vm + 408) 8 = cap
  /-- The size of the program. -/
  size : key.length = 32
  /-- Its capacity is legal. -/
  large : 32 ≤ cap.toNat ∧ cap.toNat < 2 ^ 63
  /-- The fields up to the hash cache are inputs. -/
  fixed : Span I vm 128
  /-- The flags of btcd. -/
  flags : readLE m vm 4 = Spend.flagWord flags

/-- The bit of the Taproot rule in the flags of btcd. -/
theorem taproot_flag {flags : Script.Flags} (on : flags.taproot = true) :
    Spend.flagWord flags &&& 65536 ≠ 0 := by
  cases flags
  revert on
  decide +revert +kernel

/-- The bits that reject unknown leaf versions and OP_SUCCESS opcodes are clear. -/
theorem lenient_flags (flags : Script.Flags) : Spend.flagWord flags &&& 0x60000 = 0 := by
  cases flags
  decide +revert +kernel

end BtcLean.Impl.ISA.X86.WitnessTap
