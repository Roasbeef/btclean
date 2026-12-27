import BtcLean.Impl.ISA.TaprootGiven
import BtcLean.Impl.ISA.TapscriptEngine
import BtcLean.Impl.ISA.TapscriptGiven

/-!
  # The inputs of one tapscript signature check in btcd's engine

  The signature opcodes find everything but the key and the signature in the
  engine: the transaction, the spent outputs, the annex, the leaf hash and the
  policy flags. One predicate collects these facts for a spending context.

  Checked claims:
  * The arguments of the signature hash are the same in every later memory that
    keeps the inputs.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Sighash (ScriptPathExtension)

/-- The engine at `vm` checks the signature `sig` under the key `key` in the
spending context `ctx`. The services accept lengths up to `most`. The signature
cache of the engine is `sc`, and the default is no cache. -/
structure TapscriptCheck (p : Permissions) (I : Word → Prop) (m : Memory) (vm x : Word)
    (ctx : SpendContext) (annex : Option (List UInt8)) (ext : ScriptPathExtension)
    (key sig : List UInt8) (most : Nat) (sc : Word := 0) : Prop where
  /-- The engine runs a tapscript. -/
  select : Tapscript (fun x => p.readable x ∧ I x) m vm x
  /-- The annex and the leaf, and the signature cache. -/
  engine : EngineAt (fun x => p.readable x ∧ I x) m vm annex ext sc
  /-- The policy flags. -/
  flags : Span (fun x => p.readable x ∧ I x) vm 4
  /-- The services accept these lengths. -/
  short : key.length ≤ most ∧ sig.length ≤ most
  /-- The memory holds the transaction of the context. -/
  body : ctx.tx.body = TxRead.body m (vm + 8)
  /-- The services accept the length of the annex. -/
  long : ∀ a, annex = some a → (Script.Sighash.serializeScriptCode a).length ≤ most
  /-- The arguments of the signature hash for the hash type of the signature. -/
  given : ∀ kind body, parsed key sig = some (kind, body) →
    Given p I m (engineArgs m vm kind) kind ctx.index ctx.spentOutputs most

/-- The policy flag that forbids keys of an unknown length. -/
def discourages (m : Memory) (vm : Word) : Bool := (readLE m vm 4).getLsbD 19

/-- The length of a list decides whether it is empty. -/
theorem empty_word {bytes : List UInt8} (short : bytes.length < 2 ^ 64) :
    (word bytes.length = 0) = (bytes = []) := by
  rw [← List.length_eq_zero_iff]
  refine propext ⟨fun nil => ?_, fun nil => by rw [nil]; rfl⟩
  have := congrArg BitVec.toNat nil
  rwa [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt short] at this

variable {P : Word → Prop} {m heap : Memory} {vm sc : Word} {annex : Option (List UInt8)}
  {ext : ScriptPathExtension}

/-- The arguments of the signature hash stay the same. -/
theorem EngineAt.args (h : EngineAt P m vm annex ext sc) (same : ∀ y, P y → heap y = m y)
    (kind : UInt8) : engineArgs heap vm kind = engineArgs m vm kind := by
  have field (off : Nat) (inner : off + 8 ≤ 56) :
      readLE heap (vm + 72 + word off) 8 = readLE m (vm + 72 + word off) 8 :=
    read_kept same (h.1.field off 8 inner)
  have a := field 0 (by decide)
  have b := field 24 (by decide)
  have c := field 32 (by decide)
  have d := field 40 (by decide)
  rw [BitVec.add_assoc] at a b c d
  unfold engineArgs
  rw [show (72 : Word) + word 0 = 72 by decide] at a
  rw [show (72 : Word) + word 24 = 96 by decide] at b
  rw [show (72 : Word) + word 32 = 104 by decide] at c
  rw [show (72 : Word) + word 40 = 112 by decide] at d
  rw [a, b, c, d]

/-- The engine stays the same. -/
theorem EngineAt.kept (h : EngineAt P m vm annex ext sc) (same : ∀ y, P y → heap y = m y) :
    EngineAt P heap vm annex ext sc := by
  refine ⟨h.1, ?_, h.2.2.kept same⟩
  have field := read_kept same (h.1.field 16 8 (by decide))
  rw [BitVec.add_assoc, show (72 : Word) + word 16 = 88 by decide] at field
  exact field.trans h.2.1

end BtcLean.Impl.ISA.Taproot
