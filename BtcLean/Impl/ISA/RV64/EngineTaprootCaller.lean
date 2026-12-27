import BtcLean.Impl.ISA.LeafBase
import BtcLean.Impl.ISA.RV64.EngineProgramCaller
import BtcLean.Impl.ISA.RV64.EngineSource
import BtcLean.Impl.ISA.RV64.EngineTabled
import BtcLean.Impl.ISA.RV64.KeyPathCopied
import BtcLean.Impl.ISA.RV64.KeyPathRun
import BtcLean.Impl.ISA.RV64.LeafCode
import BtcLean.Impl.ISA.RV64.LoopTapSpend
import BtcLean.Impl.ISA.RV64.SteadyCache
import BtcLean.Impl.ISA.RV64.TapscriptCalls
import BtcLean.Impl.ISA.RV64.TreeTools

/-!
  # What a Taproot spend needs from the caller on RV64

  The caller gives a source of spent outputs. NewEngine puts the answer into a table, and
  the signature hash of a Taproot spend reads this table.

  Checked claims:
  * `TaprootCaller.base`: the new engine has the arguments of the signature hash for every
    hash type.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.RV64.Taproot (BuildTools CallTools TreeTools checkCost)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (given_copied keyCost)
open BtcLean.Impl.ISA.RV64.WitnessTree (LeafCode)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (Given engineArgs)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext witnessSerializedSize)
open BtcLean.Script.Sighash (serializeScriptCode)
open BtcLean.Script.Taproot (annex? stripAnnex)

/-- The inputs of Execute after a lookup. The entry of the signed input in the table at `q` is
an input besides the older ones. -/
def withCell (r : Nat → Word) (q : Word) (I : Word → Prop) (x : Word) : Prop :=
  I x ∨ Hits (cell r q, 8) x

/-- The arguments of the signature hash as the caller of NewEngine knows them. The table of
spent outputs is at `q` and has `n` entries. -/
def tableArgs (r : Nat → Word) (q n : Word) (kind : UInt8) :
    ISA.Taproot.Args :=
  ⟨r 17, kind.toUInt32, r 13, r 14, q, n⟩

/-- The heap for a Taproot spend. A step of the loop takes at most `fee`, a service at most
`call`, the errors of a tapscript at most `more`, and a copy of the stack at most `big`. -/
def taprootBudget (H : GoHeap) (fee call more big : Nat) (witness : List (List UInt8)) : Nat :=
  match (stripAnnex witness).reverse with
  | [] => 4 * H.charge 24
  | [_] => 3 * H.charge 24 + keyCost H call (annex? witness)
  | control :: script :: _ => script.length * fee + 3 * H.charge 24 + (3 * H.charge 24 +
      leafPrice H call more control + (WitnessKeyHash.payCost H + (H.charge 96 + H.charge 24 +
        big + H.charge 24)))

/-- What the caller of NewEngine provides in addition for a Taproot output. The source of
spent outputs answers with the output at `out` for the signed one of `n` inputs. A call of the
runtime or of a package may use `e` bytes of the stack and takes at most `call` from the heap,
and it accepts lengths up to `most`. -/
structure TaprootCaller (p : Permissions) (lib : Library) (live I : Word → Prop)
    (respond : State → Option State) (H : GoHeap) (a : StackArea)
    (room : Nat) (m : Memory) (r : Nat → Word) (old script len cap n row method out : Word)
    (ctx : SpendContext) (items : List Item)
    (cost inner fee need big spare e call most more : Nat) :
    Prop where
  /-- verifyTaprootKeySpend. -/
  spends : Linked p I m (Taproot.spend, btcdRV64VerifyTaprootKeySpend)
  /-- The code and the services for the Taproot data and a signature. -/
  build : BuildTools p lib H e I m e call most
  /-- The code that checks a signature in a tapscript. -/
  texts : ∀ t ∈ [Taproot.makerText, Taproot.dispatchText, Taproot.scriptText, Taproot.annexed true,
    (btcdRV64ScriptPathWithVersionBase, btcdRV64ScriptPathWithVersion)], Linked p I m t
  /-- The code and the services for the commitment to a tapscript. -/
  tree : TreeTools p lib H I m e call most
  /-- The processor flag that a byte comparison reads. -/
  vector : Constant p I m (vectorFlag, #[0])
  /-- The code and the tables that look for an OP_SUCCESS opcode. -/
  leaf : LeafCode p lib H (r 27) I m more
  /-- The services keep the cache of type assertions valid. -/
  steady : SteadyCache p lib H
  /-- Every memory with room for an error has a valid cache of type assertions. -/
  cached : ∀ heap, H.charge 24 ≤ H.room heap → writerAssert.Cached p H heap
  /-- Address zero cannot be read. -/
  null : ¬p.readable 0
  /-- The stack bound of the goroutine is an input. -/
  bound : Span I (r 27 + 16) 8
  /-- The locking script has an address. -/
  present : r 10 ≠ 0
  /-- The arguments of the signature hash. The table has the answer of the source. -/
  given : ∀ q, Allocated p live (lookup old) q (8 * n.toNat) → ∀ kind,
    Given p (withCell r q I) (storeLE 8 m (cell r q) out) (tableArgs r q n kind) kind ctx.index
      ctx.spentOutputs most
  /-- The services accept every item of the stack and of the witness. -/
  short : 520 ≤ most ∧ ∀ x ∈ items, (serializeScriptCode x.bytes).length + 1 ≤ most
  /-- The items and the budget for signatures have 31-bit sizes. -/
  small : (∀ x ∈ items, x.bytes.length < 2 ^ 31) ∧
    witnessSerializedSize (items.map Item.bytes).reverse + 50 < 2 ^ 31
  /-- The stack for the signature check of a tapscript. -/
  stack : 8 ≤ e ∧ e + 1848 ≤ need
  /-- The heap for one signature check of a tapscript. -/
  price : ∀ ext, let turn := checkCost H call ext (annex? (items.map Item.bytes).reverse)
    turn + H.charge 1 ≤ inner ∧ H.charge 24 + turn + H.charge 9 ≤ inner
  /-- The heap for the other opcodes of a tapscript. -/
  fees : ∀ x ∈ items, LoopFees H x.bytes.length cost inner fee
  /-- The heap. -/
  rich : taprootBudget H fee call more big (items.map Item.bytes).reverse ≤ spare
  /-- For every returned engine with a table at `q`, the heap and the stack are ready for
  Execute. -/
  later : ∀ g vm pair main alt s q,
    Built false g (SourcedAt p live respond old m r n row method out q) p live respond old vm pair
      main alt r m script len cap s → Tabled p live old r n out vm q s.mem →
    Arrival p H a (r 27) (withCell r q I) vm pair main alt s.mem ∧ room ≤ H.room s.mem

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {room room' i count need cost inner fee big spare e call most more : Nat} {m : Memory}
  {r : Nat → Word} {old vm pair main alt n row method out q : Word} {sig pk : List UInt8}
  {lib : Library}
  {flags : Script.Flags} {ctx : SpendContext} {s : State} {items : List Item} {hash : Bool}
  {g : Fin 4 → Word}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count sig.length}

/-- A word that is stored equals the word in memory, byte by byte. -/
private theorem word_bytes {heap : Memory} {a : Word} (same : readLE heap a 8 = readLE m a 8) :
    ∀ i < 8, heap (a + word i) = m (a + word i) := by
  intro i lt
  have byte (m : Memory) : ((readLE m a 8) >>> (8 * i)).truncate 8 = m (a + word i) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases i <;> interval_cases j <;> simp [readLE, word]
  rw [← byte heap, ← byte m, same]

/-- The new engine has the arguments of the signature hash. The inputs are those of Execute,
the entry of the table and the first 128 bytes of the engine. -/
theorem TaprootCaller.base
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
    (A : TaprootCaller p lib live I respond H a room' m r old at_.script (word sig.length)
      at_.cap n row method out ctx items cost inner fee need big spare e call most more)
    (inside : (r 14).toNat < n.toNat)
    (ret : Built hash g rest p live respond old vm pair main alt r m at_.script (word sig.length)
      at_.cap s)
    (arrival : Arrival p H a (r 27) (withCell r q I) vm pair main alt s.mem)
    (tab : Tabled p live old r n out vm q s.mem) :
    LeafBase p (fun x => withCell r q I x ∨ Hits (vm, 128) x) s.mem vm ctx most := by
  have ret := h.rested ret
  have fields := ret.fields
  have byte (x : Word) (seen : ISA.Multisig.Seen p I x) : s.mem x = m x := ret.same x seen.2
  have filled (x : Word) (mem : withCell r q I x) :
      s.mem x = storeLE 8 m (cell r q) out x := by
    rcases mem with input | own
    · refine (ret.same x input).trans (ScriptHash.byte_of_read ?_).symm
      refine (entry_apart tab.fresh inside
        ⟨by have := x.isLt; omega, fun j hj => ?_⟩).read_store _ _
      obtain rfl : j = 0 := by omega
      simpa using (h.inputs x input).1
    obtain ⟨j, lt, rfl⟩ := own.offset
    exact word_bytes (tab.entry.trans (readLE_store64 ..).symm) _ lt
  have wide : ∀ x, I x → withCell r q I x := fun _ => .inl
  have checks := (h.inside ret arrival wide (taken_covers wide)).checks
  have moved : Spend.TxRead.SameHeader s.mem (r 13) (vm + 8) := fun k => by
    have lt := k.isLt
    refine Eq.trans ?_ (Spend.TxRead.Spans.keep byte
      (h.spans.header.field (8 * k.val) 8 (by omega))).symm
    refine Eq.trans ?_ (fields.tx k)
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  have own (off k : Nat) (fits : off + k ≤ 128) :
      Span (ISA.Multisig.Seen p fun x => withCell r q I x ∨ Hits (vm, 128) x) (vm + word off) k :=
    ⟨(arrival.engine.read.field off k (by omega)).1, fun j hj =>
      ⟨(arrival.engine.read.field off k (by omega)).2 j hj, .inr (by
        have := hits_offset (a := vm) (n := 128) (i := off + j) (by omega)
        rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this)⟩⟩
  exact {
    fields := own 72 56 (by decide)
    cache := checks.cache
    body := checks.body
    hash := fun kind => by
      have here := (A.given q tab.fresh kind).kept filled
        (J := fun x => withCell r q I x ∨ Hits (vm, 128) x) fun _ => .inl
      have there := given_copied here moved (own 8 64 (by decide)) checks.lined.header
      have eq : engineArgs s.mem vm kind = { tableArgs r q n kind with tx := vm + 8 } := by
        simp only [engineArgs, tableArgs, ret.caches.2.1, tab.slice.1, tab.slice.2.1,
          show readLE s.mem (vm + 72) 8 = r 14 from fields.index]
      rw [eq]
      exact there
    most := A.short.1 }

end BtcLean.Impl.ISA.RV64.NewEngine
