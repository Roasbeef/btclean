import BtcLean.Impl.ISA.X86.KeyPathDecides
import BtcLean.Impl.ISA.X86.KeyPathReturned
import BtcLean.Impl.ISA.X86.KeyPathSupplies
import BtcLean.Impl.ISA.X86.TapPathEngine

/-!
  # btcd's NewEngine and Execute for a key spend of Taproot on x86-64

  The caller passes the arguments of the spend to NewEngine and then calls
  Execute. The premises are the program in memory, the transaction, the two
  scripts, the witness, the cached hashes, the spent output, the contracts of
  the library, and enough stack and heap.

  Checked claims:
  * NewEngine returns an engine and a nil error, and Execute returns nil if and
    only if the consensus rule `scriptCheck` accepts the input.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (verifyTaproot_keyPath versionOneScript)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.Loop (Fees)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.WitnessTap (taproot_flag)
open BtcLean.Script (scriptCheck)
open BtcLean.Script.Taproot (annex?)

set_option maxRecDepth 65536

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags}
  {old fs ra n rows row itab obj method out wit : Word} {items : List Item}
  {wcap most spare base F need call : Nat} {key sig : List UInt8} {i count : Nat}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
  {flags : Script.Flags} {lib : Library} {fee : Fees} {coins : List Coin} {tx : Tx}
  {input : TxIn} {coin : Coin}

/-- The heap for the check and for the two checks of the stack. -/
def keyBudget (H : GoHeap) (fee low : Nat) (items : List Item) : Nat :=
  WitnessTap.tapBudget H low (keyCost H fee (annex? (items.map Item.bytes).reverse))

/-- For every spend by the key path of Taproot, NewEngine returns an engine, and Execute agrees
with the full Script check. The witness has the signature and possibly an annex. -/
theorem KeyCaller.spends
    (h : KeyCaller p live I respond H a (34 * F + spare) m r f old fs ra n rows row itab obj method
      out wit items wcap most key sig at_ flags ⟨coins.map Coin.output, i, tx⟩)
    (g : KeySupplies p lib H a fee I m tx.body base F need call most)
    (rich : keyBudget H call base items ≤ spare)
    (selected : tx.body.inputs.val[i]? = some input) (coined : coins[i]? = some coin)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = versionOneScript key)
    (witness : tx.inputWitness i = (items.map Item.bytes).reverse) :
    ∃ vm pair main alt q s, ReturnedFetched p live respond old fs vm pair main alt r f m at_.script
        at_.cap (nativeWords r 1 key.length) n row obj method out q s ∧
      Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  have least := g.least
  have ⟨deep, cached⟩ := WitnessTap.TapSupplies.bounds (ctx := ⟨coins.map Coin.output, i, tx⟩)
    g.toTapSupplies flags
  refine h.toTapCaller.spends (tall := fee.stack + 1104) (V := Signed _ items key sig)
    g.toTapSupplies (fun vm pair main alt q s ret opened same => ?_)
    (by rw [verifyTaproot_keyPath h.shape]) (by omega) rich selected coined
    (by simpa using h.spent) left right witness
  exact (h.given ret opened same).decides opened.fixed
    (by rw [opened.flags]; exact taproot_flag h.active.2) opened.spend.mark (g.code.steady same)
    (g.spend.steady same) (g.tools.steady same) cached ⟨least, le_rfl⟩

end BtcLean.Impl.ISA.X86.WitnessKeyPath
