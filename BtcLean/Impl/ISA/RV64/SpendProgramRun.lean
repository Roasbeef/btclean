import BtcLean.Impl.ISA.RV64.ProgramSpend
import BtcLean.Impl.ISA.RV64.SpendSegwitState

/-!
  # A P2WPKH spend in the concrete state on RV64

  The concrete state has one signature, one key and one hash. It meets all
  assumptions of the P2WPKH theorem, so they do not contradict each other.

  Checked claims:
  * Started in this state, btcd answers as the Script rule, for every signature
    and key of at most 520 bytes. No assumption about the memory, the stack or
    the runtime is left.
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

/-- A signature and a key, with empty hashes. -/
def items (short : sig.length ≤ 520 ∧ key.length ≤ 520) : Wit where
  count := 2
  sig := sig
  key := key
  script := []
  sums := List.replicate 96 0
  sigShort := short.1
  keyShort := short.2
  scriptShort := by simp
  full := by simp

/-- The witness of the input. -/
def pairStack (short : sig.length ≤ 520 ∧ key.length ≤ 520) : WitnessStack :=
  ⟨[⟨sig, by omega⟩, ⟨key, by omega⟩], by simp⟩

/-- btcd's NewEngine and Execute, started in the concrete state, answer as the
Script rule for every signature and key of at most 520 bytes. No assumption
about the memory, the stack or the runtime is left. -/
theorem runs_program {coin : Coin} (size : digest.length = 20)
    (short : sig.length ≤ 520 ∧ key.length ≤ 520)
    (rules : flags.p2sh = true ∧ flags.witness = true) (yes : Script.castToBool digest = true)
    (pays : coin.output.scriptPubKey.code.val = program 0x14 digest)
    (amount : coin.output.value = 5000) :
    ∃ vm pair main alt s,
      ReturnedProgram access Live respond old vm pair main alt (segwitRegs 0x14 flags)
        (segwitMem 0x14 digest (items short)) 0x40010000 (word 0) digest.length s ∧
      Served access (library arena) (fun t => t.pc = 0x10000 ∧ t.regs 2 = old + 200 ∧
        (t.regs 10 == 0) = Script.scriptCheck flags [coin] 0
          (segwitSpending 0x14 digest (items short) (pairStack short) (by
            simp [WitnessStack.NonEmpty, pairStack])))
        (invoke s 0x10000) := by
  have range : 2 ≤ (0x14 : UInt8).toNat ∧ (0x14 : UInt8).toNat ≤ 40 := by decide
  have list := inputs_eq size range (items short)
  have body := spending_body (wit := items short) (held := pairStack short)
    (some_ := by simp [WitnessStack.NonEmpty, pairStack]) size range
  have h := programEntry size range (items short) Nat.two_pos program_room rules
    (coins := [coin].map Coin.output) body ⟨coin.output, rfl, amount⟩
  rw [← responds]
  have words := fun i (hi : i < 9) => header_word size range (items short) hi
  have item (a : Word) (l : List UInt8) (lo : 0x40000000 ≤ a.toNat)
      (hi : a.toNat + 520 ≤ 0x40010000) (small : l.length ≤ 520)
      (at_ : (a, octets l) ∈ spend [] (program 0x14 digest) (supplied 0x14 digest (items short))) :
      Span Input a l.length ∧ Span access.readable a l.length ∧
        ∀ i (hi : i < l.length),
          segwitMem 0x14 digest (items short) (a + word i) = l[i].toBitVec :=
    ⟨high_input (le_trans (by decide) lo) (by omega), readable (by omega),
      bytes_at size range (items short) at_⟩
  exact agree_witnessKeyHash (sigPtr := 0x40001000) (keyPtr := 0x40002000)
    (sigCap := sig.length) (keyCap := key.length) (sig := sig) (key := key) h
    (by rw [body, list]; rfl)
    (by rw [body, list]; rfl) rfl
    (input_script none_short (program_short size range)) pays rfl yes
    ⟨by simpa using words 0 (by decide), words 1 (by decide), words 2 (by decide)⟩
    ⟨by simpa [word] using words 3 (by decide), words 4 (by decide), words 5 (by decide)⟩
    (item _ _ (by decide) (by decide) short.1 (by simp [spend, supplied, Wit.stamp, items]))
    (item _ _ (by decide) (by decide) short.2 (by simp [spend, supplied, Wit.stamp, items]))
    short ⟨⟨le_rfl, by omega⟩, le_rfl, by omega⟩

end BtcLean.Impl.ISA.RV64.Example
