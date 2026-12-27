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
open BtcLean.Impl.ISA.X86.Loop (Fees taken_covers)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.WitnessTap (SignInputs TapReturned taproot_flag)
open BtcLean.Script (scriptCheck)
open BtcLean.Script.Taproot (annex? stripAnnex)

set_option maxRecDepth 65536

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags}
  {old fs ra n rows row itab obj method out wit : Word} {items : List Item}
  {wcap most spare base F need call : Nat} {key sig : List UInt8} {i count : Nat}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
  {flags : Script.Flags} {lib : Library} {fee : Fees} {coins : List Coin} {tx : Tx}
  {input : TxIn} {coin : Coin} {sc : Word}
  {C : (Word → Prop) → Memory → Word → Prop}

/-- The heap for the check and for the two checks of the stack. -/
def keyBudget (H : GoHeap) (fee low : Nat) (items : List Item) : Nat :=
  WitnessTap.tapBudget H low (keyCost H fee (annex? (items.map Item.bytes).reverse))

/-- For every spend by the key path of Taproot, Execute agrees with the full Script check on every
engine that NewEngine returns. The witness has the signature and possibly an annex. The caller
passes the signature cache `sc`, for which CheckSignature returns the BIP340 verdict, and it meets
its contract for ECDSA for the caches that `C` allows. -/
theorem key_agrees {J : Word → Prop} {vm pair main alt x : Word} {o : Word × Word} {s : State}
    (h : TapReturned p live I J respond H a (34 * F + spare) m r f old fs ra wit items wcap key at_
      flags ⟨coins.map Coin.output, i, tx⟩ vm pair main alt x o s sc)
    (sign : SignInputs p J s.mem ⟨coins.map Coin.output, i, tx⟩ x o most)
    (g : KeySupplies p lib H a fee I m tx.body base F need call most)
    (shape : stripAnnex (items.map Item.bytes).reverse = [sig]) (length : sig.length ≤ most)
    (annex : ∀ y, annex? (items.map Item.bytes).reverse = some y →
      (Script.Sighash.serializeScriptCode y).length ≤ most)
    (rich : keyBudget H call base items ≤ spare)
    (selected : tx.body.inputs.val[i]? = some input) (coined : coins[i]? = some coin)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = versionOneScript key)
    (witness : tx.inputWitness i = (items.map Item.bytes).reverse)
    (cache : SigCache.TapCache p lib H (fee.stack + 128) most call I m sc)
    (held : ∀ K heap, (∀ x, I x → K x ∧ heap x = m x) → C K heap sc)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H fee.stack fee.check K heap →
      SigCache.Checks p lib H (120 + fee.stack) fee.check K heap (C K heap)) :
    Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  have least := g.least
  have ⟨deep, cached⟩ := WitnessTap.TapSupplies.bounds (ctx := ⟨coins.map Coin.output, i, tx⟩)
    g.toTapSupplies flags
  have same := h.rested.carry h.wide
  have opened := h.opened (taken_covers h.wide)
  refine h.agreesBy (tall := fee.stack + 1104) (V := Signed _ items key sig) g.toTapSupplies ?_
    (by rw [verifyTaproot_keyPath shape]) (by omega) rich selected coined
    (by simpa using sign.spent) left right witness held checks
  exact (key_returned h sign shape length annex cache).decides opened.fixed
    (by rw [opened.flags]; exact taproot_flag h.active.2) opened.spend.mark (g.code.steady same)
    (g.spend.steady same) (g.tools.steady same) cached ⟨least, le_rfl⟩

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
  obtain ⟨vm, pair, main, alt, q, s, ret⟩ := h.returns
  exact ⟨vm, pair, main, alt, q, s, ret, key_agrees (h.returned ret) (h.signs ret) g h.shape
    h.length h.annex rich selected coined left right witness
    (SigCache.TapCache.none g.tools.verify.schnorr rfl) (C := fun _ _ x => x = 0) (fun _ _ _ => rfl)
    fun K heap _ => (g.runtime.signing K heap).checks⟩

end BtcLean.Impl.ISA.X86.WitnessKeyPath
