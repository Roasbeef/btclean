import BtcLean.Impl.ISA.RV64.ProgramFetchedSpend
import BtcLean.Impl.ISA.RV64.SpendProgramFetched
import BtcLean.Impl.ISA.RV64.SpendProgramRun

/-!
  # A P2WPKH spend with a fetcher in the concrete state on RV64

  Checked claims:
  * Started in this state, btcd answers as the Script rule, for every signature
    and key of at most 520 bytes and every amount. No assumption about the
    memory, the stack or the runtime is left.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute (invoke)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime
open BtcLean.Impl.ISA.RV64.WitnessKeyHash

set_option maxRecDepth 32768

variable {digest sig key : List UInt8} {flags : Script.Flags}

/-- A signature and a key, with a fetcher for an output of `pay`. -/
abbrev fetchedItems (short : sig.length ≤ 520 ∧ key.length ≤ 520) (pay : UInt64) : Wit :=
  (items short).fetched pay (word ((0x14 : UInt8).toNat + 2))

/-- btcd's NewEngine and Execute, started in the concrete state with a
fetcher, answer as the Script rule for every signature and key of at most 520
bytes and every amount. No assumption about the memory, the stack or the runtime
is left. -/
theorem runs_programFetched {coin : Coin} (size : digest.length = 20)
    (short : sig.length ≤ 520 ∧ key.length ≤ 520)
    (rules : flags.p2sh = true ∧ flags.witness = true) (yes : Script.castToBool digest = true)
    (pays : coin.output.scriptPubKey.code.val = program 0x14 digest) :
    ∃ vm pair main alt q s,
      ReturnedOutputs access Live respond old vm pair main alt
        (fetchRegs 0x14 flags coin.output.value.toBitVec lateTable lateFetcher)
        (segwitMem 0x14 digest (fetchedItems short coin.output.value)) 0x40010000 (word 0)
        digest.length 1 0x40000200 fetchBase lateFetcher q s ∧
      Served access (library arena) (fun t => t.pc = 0x10000 ∧ t.regs 2 = old + 200 ∧
        (t.regs 10 == 0) = Script.scriptCheck flags [coin] 0
          (segwitSpending 0x14 digest (fetchedItems short coin.output.value) (pairStack short) (by
            simp [WitnessStack.NonEmpty, pairStack])))
        (invoke s 0x10000) := by
  have range : 2 ≤ (0x14 : UInt8).toNat ∧ (0x14 : UInt8).toNat ≤ 40 := by decide
  have list := inputs_eq size range (fetchedItems short coin.output.value)
  have body := spending_body (wit := fetchedItems short coin.output.value) (held := pairStack short)
    (some_ := by simp [WitnessStack.NonEmpty, pairStack]) size range
  have h := programFetched size range (items short) Nat.two_pos program_room rules
    (coins := [coin].map Coin.output) body ⟨coin.output, rfl, rfl⟩
  rw [← responds]
  have words := fun i (hi : i < 9) => header_word size range
    (fetchedItems short coin.output.value) hi
  have item (a : Word) (l : List UInt8) (lo : 0x40000000 ≤ a.toNat)
      (hi : a.toNat + 520 ≤ 0x40010000) (small : l.length ≤ 520)
      (at_ : (a, octets l) ∈ spend [] (program 0x14 digest)
        (supplied 0x14 digest (fetchedItems short coin.output.value))) :
      Span Input a l.length ∧ Span access.readable a l.length ∧
        ∀ i (hi : i < l.length),
          segwitMem 0x14 digest (fetchedItems short coin.output.value) (a + word i) =
            l[i].toBitVec :=
    ⟨high_input (le_trans (by decide) lo) (by omega), readable (by omega),
      bytes_at size range (fetchedItems short coin.output.value) at_⟩
  exact agree_programFetched (sigPtr := 0x40001000) (keyPtr := 0x40002000)
    (sigCap := sig.length) (keyCap := key.length) (sig := sig) (key := key) h
    (by rw [body, list]; rfl)
    (by rw [body, list]; rfl) rfl
    (input_script none_short (program_short size range)) pays rfl yes
    ⟨by simpa using words 0 (by decide), words 1 (by decide), words 2 (by decide)⟩
    ⟨by simpa [word] using words 3 (by decide), words 4 (by decide), words 5 (by decide)⟩
    (item _ _ (by decide) (by decide) short.1
      (by simp [spend, supplied, Wit.fetched, Wit.stamp, items]))
    (item _ _ (by decide) (by decide) short.2
      (by simp [spend, supplied, Wit.fetched, Wit.stamp, items]))
    short ⟨⟨le_rfl, by omega⟩, le_rfl, by omega⟩

end BtcLean.Impl.ISA.RV64.Example
