import BtcLean.Impl.ISA.X86.EngineRested
import BtcLean.Impl.ISA.X86.TapPathCaller

/-!
  # NewEngine has returned an engine for a Taproot output on x86-64

  The caller of NewEngine can pass the cached hashes of the transaction, or NewEngine can compute
  them. Execute runs in the same way after both. This module states what it needs in both cases.

  Checked claims:
  * The module contains no theorem.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTap

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (versionOneScript)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Script (SpendContext)

/-- NewEngine has returned the engine `vm` in the state `s`. Its engine points to the hashes at `x`
and to the table `o` of the spent outputs. The set `J` holds the inputs of Execute that are older
than the engine or that NewEngine added. The witness is at `wit`, and `room` bytes of the heap are
left. -/
structure TapReturned (p : Permissions) (live I J : Word → Prop) (respond : State → Option State)
    (H : GoHeap) (a : StackArea) (room : Nat) (m : Memory) (r : Nat → Word) (f : Flags)
    (old fs ra wit : Word) (items : List Item) (wcap : Nat) (key : List UInt8) {i count : Nat}
    (at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length)
    (flags : Script.Flags) (ctx : SpendContext) (vm pair main alt x : Word) (o : Word × Word)
    (s : State) (sc : Word := 0) : Prop extends
    EngineBase p live I respond a m r f old fs ra (sig := []) (pk := versionOneScript key) at_ flags
      ctx sc where
  /-- The rules of SegWit and Taproot are active. -/
  active : flags.witness = true ∧ flags.taproot = true
  /-- The program has 32 bytes. -/
  program : key.length = 32
  /-- Every item of the witness with bytes has an address. -/
  present : ∀ y ∈ items, y.bytes ≠ [] → y.ptr ≠ 0
  /-- The slice of the witness in the signed input. -/
  slice : RV64.NewEngine.SliceAt m (Spend.TxRead.entry m (r 7 + 8) ctx.index + 64) wit
    (word items.length) (word wcap)
  /-- The items of the witness. The last one is the first one here. -/
  held : Witnessed p I m wit items
  /-- btcd reads at most 4,000,000 items from the network. -/
  small : items.length < 2 ^ 29
  /-- The state for the caller. -/
  rested : Rested false I vm pair main alt r x m at_.script (word ([] : List UInt8).length) at_.cap
    s (some (nativeWords r 1 key.length)) o
  /-- The heap and the stack are ready for Execute. -/
  arrival : Loop.Arrival p H a (r 14) J vm pair main alt s.mem
  /-- The older inputs are inputs of Execute. -/
  wide : ∀ y, I y → J y
  /-- The heap that is left. -/
  left : room ≤ H.room s.mem

end BtcLean.Impl.ISA.X86.WitnessTap
