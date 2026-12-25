import BtcLean.Impl.ISA.LoopTapSigns
import BtcLean.Impl.ISA.TapReady

/-!
  # What the signatures of a tapscript take from the spend

  A signature opcode in a tapscript reads the transaction and the spent outputs, which are
  there from the start. The annex and the leaf hash come from the Taproot data, which btcd
  allocates in the middle of the run.

  Checked claims:
  * Together the two parts give all inputs of the signatures.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend (TxRead.Spans TxRead.body)
open BtcLean.Impl.ISA.Taproot (TapReady engineArgs parsed read_kept)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

/-- The inputs that do not depend on the script. The engine is at `vm`, and a message has at
most `most` bytes. -/
structure TapBase (p : Permissions) (I : Word → Prop) (m : Memory) (vm : Word)
    (ctx : SpendContext) (annex : Option (List UInt8)) (most : Nat) : Prop where
  /-- The fields of the engine up to the hash cache are inputs. -/
  fixed : Span I vm 128
  /-- There is no signature cache. -/
  cache : readLE m (vm + 88) 8 = 0
  /-- The transaction. -/
  tx : TxRead.Spans (fun y => p.readable y ∧ I y) m (vm + 8)
  /-- It is the transaction of the context. -/
  body : ctx.tx.body = TxRead.body m (vm + 8)
  /-- The services accept the length of the annex. -/
  long : ∀ a, annex = some a → (Script.Sighash.serializeScriptCode a).length ≤ most
  /-- They accept every item of the stack. -/
  items : 520 ≤ most
  /-- The arguments of the signature hash for every hash type of a signature. -/
  given : ∀ key sig kind body, parsed key sig = some (kind, body) →
    Taproot.Given p I m (engineArgs m vm kind) kind ctx.index ctx.spentOutputs most

variable {p : Permissions} {I J : Word → Prop} {m heap : Memory} {vm x budget : Word}
  {ctx : SpendContext} {witness : List (List UInt8)} {annex : Option (List UInt8)}
  {leaf : Hash256} {most : Nat}

/-- The inputs stay valid if their bytes stay the same. -/
theorem TapBase.steady (h : TapBase p I m vm ctx annex most)
    (same : ∀ y, I y → J y ∧ heap y = m y) : TapBase p J heap vm ctx annex most := by
  have both : ∀ y, p.readable y ∧ I y → heap y = m y := fun y h => (same y h.2).2
  have field (off : Nat) (fits : off + 8 ≤ 128) :
      readLE heap (vm + word off) 8 = readLE m (vm + word off) 8 :=
    read_kept (fun y mem => (same y mem).2) (h.fixed.field off 8 fits)
  exact {
    fixed := h.fixed.mono fun y mem => (same y mem).1
    cache := (field 88 (by decide)).trans h.cache
    tx := (h.tx.kept both).mono fun y mem => ⟨mem.1, (same y mem.2).1⟩
    body := h.body.trans (h.tx.body both).symm
    long := h.long
    items := h.items
    given := fun key sig kind body found => by
      have args : engineArgs heap vm kind = engineArgs m vm kind := by
        have a : readLE heap (vm + 96) 8 = readLE m (vm + 96) 8 := field 96 (by decide)
        have b : readLE heap (vm + 72) 8 = readLE m (vm + 72) 8 := field 72 (by decide)
        have c : readLE heap (vm + 104) 8 = readLE m (vm + 104) 8 := field 104 (by decide)
        have d : readLE heap (vm + 112) 8 = readLE m (vm + 112) 8 := field 112 (by decide)
        rw [engineArgs, engineArgs, a, b, c, d]
      rw [args]
      exact (h.given key sig kind body found).kept (fun y mem => (same y mem).2)
        fun y mem => (same y mem).1 }

/-- The Taproot data at `x` gives the other inputs. -/
theorem TapBase.signs (h : TapBase p J m vm ctx (Script.Taproot.annex? witness) most)
    (r : TapReady p I m x budget witness leaf.bytes) (sub : ∀ y, I y → J y)
    (read : Span p.readable x 65) (record : Span J x 24) (hash : Span J (x + 28) 32) :
    TapSigns p J m vm x ctx (Script.Taproot.annex? witness) leaf most where
  read := read
  record := ⟨record.1, fun i lt => ⟨read.2 i (by omega), record.2 i lt⟩⟩
  plain := r.plain
  slice a some_ := ⟨(r.slice a some_).1, { (r.slice a some_).2 with
    span := (r.slice a some_).2.span.mono fun y mem => ⟨mem.1, sub y mem.2⟩ }⟩
  hash := ⟨hash.1, fun i lt => ⟨(read.field 28 32 (by decide)).2 i lt, hash.2 i lt⟩⟩
  leaf := r.leaf
  cache := h.cache
  tx := h.tx
  body := h.body
  long := h.long
  items := h.items
  given := h.given

end BtcLean.Impl.ISA.Loop
