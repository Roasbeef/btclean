import BtcLean.Consensus.BlockScripts
import BtcLean.Impl.ISA.RV64.Chain.Connect.ScriptCaches
import BtcLean.Impl.ISA.RV64.Chain.Connect.SpentOutputs
import BtcLean.Impl.ISA.RV64.Chain.Connect.TxFit
import BtcLean.Impl.ISA.RV64.Chain.StateInvalid.RefusedState
import BtcLean.Script.Spend.ScriptCheck

/-!
# A call of `CheckInputScripts`

`ConnectBlock` calls `CheckInputScripts` for each transaction that is not a coinbase. The function
runs the scripts of all inputs. It leaves the outputs that the transaction spends in the data object
of the transaction. This module says what the whole function does, so that `ConnectBlock` can use it
as a function that returns.

Checked claims:

* `ChecksScripts.frozen`: the function keeps its behavior from any later memory on.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (InputScriptsPass)
open BtcLean.Script (Flags scriptCheck)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {K : ScriptCaches p H} {flags : Flags} {m₀ m : Memory}

/-- The stack of the function and of the functions that it calls, with its last argument. -/
abbrev scriptStack (r : Nat → Word) : Word × Nat := (r 2 - 1048576#64, 1048592)

/-- The parts of the memory that the function may change apart from the view. -/
abbrev scriptRanges (K : ScriptCaches p H) (r : Nat → Word) : List (Word × Nat) :=
  scriptStack r :: (r 11, 72) :: (r 16, 296) :: K.ranges

/-- A call of `CheckInputScripts` with an empty state object at A1 and a fresh data object at A6. It
has no vector for script checks by other threads. -/
structure ScriptSite (V : CoinView p H) (K : ScriptCaches p H) (r : Nat → Word) (flags : Flags)
    (tx : Tx) (utxos : UtxoSet) (coins : List Coin) (F : List (Word × Nat)) (m : Memory) :
    Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (scriptStack r)
  /-- The ranges are in use. -/
  taken : ∀ q ∈ scriptRanges K r, H.Owned m q.1 q.2
  /-- They are apart from the view. -/
  off : ∀ q ∈ scriptRanges K r, ∀ f ∈ F, Apart f q
  /-- They are apart from each other. -/
  gaps : ∀ q ∈ K.ranges, Apart q (scriptStack r) ∧ Apart q (r 11, 72) ∧ Apart q (r 16, 296)
  /-- So are the stack and the two objects. -/
  own : Apart (scriptStack r) (r 11, 72) ∧ Apart (scriptStack r) (r 16, 296) ∧
    Apart (r 11, 72) (r 16, 296)
  /-- The transaction. -/
  object : TxAt p (r 10) tx m
  /-- It is not a coinbase. -/
  plain : ¬tx.Coinbase
  /-- Its sizes. -/
  fit : TxFit tx
  /-- The constants for the number of records. -/
  inverses : Inverses p m
  /-- The empty witness has its value. -/
  built : Built p lib emptyWitnessGuard m
  /-- The state object. -/
  state : EmptyState p H (r 11) m
  /-- The view. -/
  view : V.holds (r 12) utxos F m
  /-- The coins of the inputs. -/
  found : tx.inputCoins? utxos = some coins
  /-- The flags. -/
  mask : r 13 = flagArgument flags
  /-- Core asserts that the witness rules come with the script hash rules. -/
  both : flags.witness = true → flags.p2sh = true
  /-- The options to store results in the caches. -/
  option : (r 14 = 0#64 ∨ r 14 = 1#64) ∧ r 15 = r 14
  /-- The program may use the data object. -/
  data : Owned p.readable p.writable 8 (r 16, 296)
  /-- It is fresh. -/
  zeros : Zeros m (r 16) 296
  /-- The caches. -/
  place : r 17 = K.place
  /-- They are in a valid state. -/
  caches : K.holds m
  /-- The entries are right for this transaction. -/
  covers : K.covers tx coins
  /-- There is no vector for script checks by other threads. -/
  alone : readLE m (r 2) 8 = 0#64
  /-- There is room. -/
  room : ∃ k, V.room (r 12) m (k + K.need tx coins)

/-- What the function returns. It is true when all scripts pass, or false with a reason. The data
object has got the blocks `G`. The blocks of the reason were not in use in a memory `m₁` in which
all bytes of the caller outside the view were still in use. They may have been blocks of the view
at the call, because the view can return memory. -/
def ScriptBack (V : CoinView p H) (K : ScriptCaches p H) (r : Nat → Word) (flags : Flags) (tx : Tx)
    (utxos : UtxoSet) (coins : List Coin) (F : List (Word × Nat)) (m : Memory) : State → Prop :=
  Handed H ⟨coreRV64CheckInputScriptsBase, r, m⟩ (F ++ scriptRanges K r) fun q heap =>
    Through H (V.room (r 12)) F (scriptRanges K r) (K.need tx coins) m heap ∧
      ∃ F' G, Spread H m F F' ∧ V.holds (r 12) utxos F' heap ∧ K.holds heap ∧
        SpentOutputs p H (r 16 + 264#64) G heap ∧
        (∀ g ∈ G, Gained H m F g ∧ H.Owned heap g.1 g.2 ∧ ∀ f ∈ F', Apart f g) ∧
        (q 10 = 1#64 ∧ InputScriptsPass (scriptCheck flags) coins tx ∧ EmptyState p H (r 11) heap ∨
          q 10 = 0#64 ∧ ¬InputScriptsPass (scriptCheck flags) coins tx ∧
            ∃ m₁, (∀ x, H.taken m x → Outside F x → H.taken m₁ x) ∧
              RefusedState p H (r 11) (F' ++ G) m₁ heap)

/-- From the memory `m₀` on, the machine code of `CheckInputScripts` decides the Lean rule. -/
def ChecksScripts (V : CoinView p H) (K : ScriptCaches p H) (lib : Library) (flags : Flags)
    (m₀ : Memory) : Prop :=
  ∀ {r tx utxos coins F m}, Frozen p m₀ m →
    ScriptSite (lib := lib) V K r flags tx utxos coins F m →
      Leads p lib ⟨coreRV64CheckInputScriptsBase, r, m⟩ (ScriptBack V K r flags tx utxos coins F m)

/-- It does so from any later memory on. -/
theorem ChecksScripts.frozen (h : ChecksScripts V K lib flags m₀) (same : Frozen p m₀ m) :
    ChecksScripts V K lib flags m := fun later => h (same.trans later)

end BtcLean.Impl.ISA.RV64.Chain
