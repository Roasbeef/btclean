import BtcLean.Impl.ISA.RV64.ScriptProgramSpend
import BtcLean.Impl.ISA.RV64.SpendSegwitState

/-!
  # A P2WSH spend in the concrete state on RV64

  The concrete state has one signature, one key and one key hash script. It
  meets all assumptions of the P2WSH theorem, so they do not contradict each
  other.

  Checked claims:
  * The concrete memory holds the code that a script hash needs.
  * Started in this state, btcd answers as the Script rule, for every signature
    and key of at most 520 bytes and every key hash. The program is the SHA-256
    of the script. No assumption about the memory, the stack or the runtime is
    left.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute (invoke)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (ReturnedProgram)
open BtcLean.Impl.ISA.RV64.WitnessScriptHash

set_option maxRecDepth 32768

variable {inner sig key : List UInt8} {flags : Script.Flags}

/-- A signature, a key and the key hash script, with empty hashes. -/
def scriptItems (width : inner.length = 20) (short : sig.length ≤ 520 ∧ key.length ≤ 520) : Wit
  where
  count := 3
  sig := sig
  key := key
  script := Script.payToPubKeyHashScript inner
  sums := List.replicate 96 0
  sigShort := short.1
  keyShort := short.2
  scriptShort := (Spend.keyHashLength width).trans_le (by decide)
  full := by simp

/-- The witness of the input. -/
def scriptStack (width : inner.length = 20) (short : sig.length ≤ 520 ∧ key.length ≤ 520) :
  WitnessStack :=
  ⟨[⟨sig, by omega⟩, ⟨key, by omega⟩,
    ⟨Script.payToPubKeyHashScript inner, by rw [Spend.keyHashLength width]; decide⟩], by simp⟩

/-- The SHA-256 of a key hash script. -/
abbrev scriptDigest (inner : List UInt8) : List UInt8 :=
  Sha256.sha256 (Script.payToPubKeyHashScript inner)

/-- The runtime and the code for a script hash. -/
theorem script_tools {unlocking locking : List UInt8} {wit : Wit}
    (one : unlocking.length ≤ 10000) (two : locking.length ≤ 10000) :
    ScriptTools access (Responds respond) arena.strict Input (mem unlocking locking wit)
      0x1000 where
  base := verify_tools one two
  shaJump := code_linked one two (by pick_image)
  sha := code_linked one two (by pick_image)
  equalJump := code_linked one two (by pick_image)
  equal := code_linked one two (by pick_image)
  vector := data_held one two (by pick_image)
  calls := ⟨32, responds ▸ (Runtime.sha usable (by decide) performs le_rfl).toShaCalls⟩

/-- The heap has enough room for Execute. -/
theorem script_room : scriptHashCost arena.strict silent silent 64 32 ≤ 0x7f0000 := by
  decide +kernel

/-- btcd's NewEngine and Execute, started in the concrete state, answer as the
Script rule for every signature and key of at most 520 bytes. No assumption
about the memory, the stack or the runtime is left. -/
theorem runs_scriptHash {coin : Coin} (width : inner.length = 20)
    (short : sig.length ≤ 520 ∧ key.length ≤ 520)
    (rules : flags.p2sh = true ∧ flags.witness = true)
    (yes : Script.castToBool (scriptDigest inner) = true)
    (pays : coin.output.scriptPubKey.code.val = program 0x20 (scriptDigest inner))
    (amount : coin.output.value = 5000) :
    ∃ vm pair main alt s,
      ReturnedProgram access Live respond old vm pair main alt (segwitRegs 0x20 flags)
        (segwitMem 0x20 (scriptDigest inner) (scriptItems width short)) 0x40010000 (word 0)
          (scriptDigest inner).length s ∧
      Served access spendLibrary (fun t => t.pc = 0x10000 ∧ t.regs 2 = old + 200 ∧
        (t.regs 10 == 0) = Script.scriptCheck flags [coin] 0
          (segwitSpending 0x20 (scriptDigest inner) (scriptItems width short)
            (scriptStack width short) (by
            simp [WitnessStack.NonEmpty, scriptStack])))
        (invoke s 0x10000) := by
  have size : (scriptDigest inner).length = 32 := Sha256.sha256_length _
  have range : 2 ≤ (0x20 : UInt8).toNat ∧ (0x20 : UInt8).toNat ≤ 40 := by decide
  have list := inputs_eq size range (scriptItems width short)
  have body := spending_body (wit := scriptItems width short) (held := scriptStack width short)
    (some_ := by simp [WitnessStack.NonEmpty, scriptStack]) size range
  have h := programEntry size range (scriptItems width short) (Nat.succ_pos 2) script_room rules
    (coins := [coin].map Coin.output) body ⟨coin.output, rfl, amount⟩
  rw [← responds]
  have words := fun i (hi : i < 9) => header_word size range (scriptItems width short) hi
  have item (a : Word) (l : List UInt8) (lo : 0x40000000 ≤ a.toNat)
      (hi : a.toNat + 520 ≤ 0x40010000) (small : l.length ≤ 520)
      (at_ : (a, octets l) ∈ spend [] (program 0x20 (scriptDigest inner))
        (supplied 0x20 (scriptDigest inner) (scriptItems width short))) :
      Span Input a l.length ∧ Span access.readable a l.length ∧
        ∀ i (hi : i < l.length),
          segwitMem 0x20 (scriptDigest inner) (scriptItems width short) (a + word i) =
            l[i].toBitVec :=
    ⟨high_input (le_trans (by decide) lo) (by omega), readable (by omega),
      bytes_at size range (scriptItems width short) at_⟩
  have total : (Script.payToPubKeyHashScript inner).length = 25 := Spend.keyHashLength width
  have wide : BitVec.ofNat 64 (Script.payToPubKeyHashScript inner).length = 25 := by
    rw [total]
    rfl
  have third := item 0x40003000 (Script.payToPubKeyHashScript inner) (by decide) (by decide)
    (by omega) (by simp [spend, supplied, Wit.stamp, scriptItems])
  have own := parse_own none_short (program_short size range) third.1 third.2.2 (by omega)
    (Spend.keyHashParses width)
  rw [show word (Script.payToPubKeyHashScript inner).length = 25 from wide] at own
  exact agree_witnessScriptHash (sigPtr := 0x40001000) (keyPtr := 0x40002000)
    (sigCap := sig.length) (keyCap := key.length) (sig := sig) (key := key) (q := 0x40003000)
      (space := 25) h
    (script_tools none_short (program_short size range))
    (by rw [body, list]; rfl)
    (by rw [body, list]; rfl) rfl
    (input_script none_short (program_short size range)) pays rfl yes width rfl
    ⟨by simpa using words 0 (by decide), words 1 (by decide), words 2 (by decide)⟩
    ⟨by simpa [word] using words 3 (by decide), words 4 (by decide), words 5 (by decide)⟩
    ⟨by simpa [word] using words 6 (by decide), (words 7 (by decide)).trans wide,
      (words 8 (by decide)).trans wide⟩
    (item _ _ (by decide) (by decide) short.1 (by simp [spend, supplied, Wit.stamp, scriptItems]))
    (item _ _ (by decide) (by decide) short.2 (by simp [spend, supplied, Wit.stamp, scriptItems]))
    own (by rw [← total]; exact third.2.1) short ⟨⟨le_rfl, by omega⟩, le_rfl, by omega⟩

end BtcLean.Impl.ISA.RV64.Example
