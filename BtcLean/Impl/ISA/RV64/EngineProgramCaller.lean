import BtcLean.Impl.ISA.RV64.EngineLater
import BtcLean.Impl.ISA.RV64.LoopWitnessNeeds
import BtcLean.Impl.ISA.RV64.ProgramTools

/-!
  # What a P2WPKH or P2WSH spend needs from the caller on RV64

  The spend uses the BIP143 signature hash. NewEngine copies the amount of the spent output
  and the address of the cached hashes into the engine, and Execute reads them there.

  Checked claims:
  * `program_needs`: the new engine has all that Execute needs for a version-zero program.
  * `witness_slice`: the engine leads to the witness of the input.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (read_kept)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script

/-- What the caller of NewEngine provides in addition for a version-zero witness program.
The list `items` holds the witness of the input `i`, with the last item first. The slice of
the witness is at `wit`. The builder of the key hash script may use `deep` bytes of stack for
its calls, and the number `big` bounds the heap for a copy of the stack. -/
structure ProgramCaller (p : Permissions) (lib : Library) (H : GoHeap) (V E : Service)
    (I : Word → Prop) (m : Memory) (r : Nat → Word) (ctx : SpendContext) (i : Nat) (wit : Word)
    (items : List Item) (space e sum inner need deep big : Nat) : Prop where
  /-- The amount of the spent output. -/
  amount : UInt64.ofBitVec (r 8) = ctx.amount
  /-- The code and the services for the BIP143 hash. -/
  hasher : SegwitHash.Tools p lib H e sum I m
  /-- The verifier of a signature. -/
  serves : OpCheckSig.WitnessServices p lib H V (Seen p I) e sum m
  /-- Every memory with room for the hash has a valid assertion cache. -/
  cached : ∀ heap, SegwitHash.cost H sum ≤ H.room heap → writerAssert.Cached p H heap
  /-- The heap for OP_CHECKSIG. -/
  price : OpCheckSig.witnessCost H V E sum + H.charge 1 ≤ inner
  /-- The code of verifyWitnessProgram. -/
  verify : Linked p I m (btcdRV64VerifyWitnessProgramBase, btcdRV64VerifyWitnessProgram)
  /-- The builder of the key hash script and its callees. -/
  pay : WitnessKeyHash.PayTools p lib H I m deep
  /-- Every memory with room for that script has a valid assertion cache. -/
  ready : ∀ heap, WitnessKeyHash.payCost H ≤ H.room heap → writerAssert.Cached p H heap
  /-- The stack for the builder. -/
  stack : deep + 528 ≤ need
  /-- The heap for a copy of the stack. -/
  copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ big
  /-- The transaction leads to the slice of the witness. -/
  slice : SliceAt m (Spend.TxRead.entry m (r 13 + 8) i + 64) wit (word items.length) (word space)
  /-- The items of the witness. -/
  witness : Witnessed p I m wit items
  /-- btcd reads at most 4,000,000 items from the network. -/
  few : items.length < 2 ^ 29
  /-- It is the witness of the Script rule. -/
  same : ctx.tx.inputWitness i = (items.map Item.bytes).reverse

variable {p : Permissions} {live I K : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {room space i count need fee e sum inner deep big : Nat} {m : Memory} {r : Nat → Word}
  {old vm pair main alt wit : Word} {sig pk : List UInt8} {lib : Library} {flags : Script.Flags}
  {ctx : SpendContext} {s : State} {items : List Item} {hash : Bool} {g : Fin 4 → Word}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count sig.length}

namespace EngineCaller

/-- The new engine has all that `Execute` needs for the call of verifyWitnessProgram. -/
theorem call_needs
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
    (A : ProgramCaller p lib H V E I m r ctx i wit items space e sum inner need deep big)
    (ret : Built hash g rest p live respond old vm pair main alt r m at_.script (word sig.length)
      at_.cap s) (arrival : Arrival p H a (r 27) K vm pair main alt s.mem)
    (wide : ∀ x, I x → K x := by exact fun _ mem => mem) :
    ProgramCallNeeds (startJob p H flags ctx (spot vm pair main alt at_.script at_.cap)
      (given sig pk at_.script at_.cap r) (headless vm (taken vm pair K)) s.mem fee need) lib deep
        big := by
  have cover := headless_covers arrival ret.separate wide
  have after {J : Word → Prop} {heap : Memory} (more : ∀ x, headless vm (taken vm pair K) x → J x ∧
      heap x = s.mem x) : (∀ x, I x → J x) ∧ ∀ x, I x → heap x = m x :=
    ⟨fun x mem => (more x (cover.old x mem)).1, fun x mem =>
      (more x (cover.old x mem)).2.trans (h.same ret x mem)⟩
  exact {
    code := fun J heap more => A.verify.move (after more).1 (after more).2
    pay := fun J heap more => A.pay.carry (after more).1 (after more).2
    cached := A.ready
    stack := A.stack
    copy := A.copy }

/-- The new engine has all that `Execute` needs for a version-zero program. The caller gives
the cached hashes of the transaction. -/
theorem program_needs
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
    (A : ProgramCaller p lib H V E I m r ctx i wit items space e sum inner need deep big)
    (present : r 17 ≠ 0) (hashes : CachedHashes (Seen p I) m (r 17) ctx.tx.body)
    (ret : Built hash g rest p live respond old vm pair main alt r m at_.script (word sig.length)
      at_.cap s) (arrival : Arrival p H a (r 27) K vm pair main alt s.mem)
    (wide : ∀ x, I x → K x := by exact fun _ mem => mem) :
    WitnessNeeds (startJob p H flags ctx (spot vm pair main alt at_.script at_.cap)
      (given sig pk at_.script at_.cap r) (headless vm (taken vm pair K)) s.mem fee need) lib V E
        ctx e sum inner deep big := by
  have caches := ret.fields.caches
  have cover := headless_covers arrival ret.separate wide
  have after {J : Word → Prop} {heap : Memory} (more : ∀ x, headless vm (taken vm pair K) x → J x ∧
      heap x = s.mem x) : (∀ x, I x → J x) ∧ ∀ x, I x → heap x = m x :=
    ⟨fun x mem => (more x (cover.old x mem)).1, fun x mem =>
      (more x (cover.old x mem)).2.trans (h.same ret x mem)⟩
  have amount {J : Word → Prop} {heap : Memory} (more : ∀ x, headless vm (taken vm pair K) x → J x ∧
      heap x = s.mem x) : readLE heap (vm + 416) 8 = r 8 :=
    (read_kept (keep := headless vm (taken vm pair K)) (fun x mem => (more x mem).2)
      ⟨(arrival.engine.read.field 416 8 (by decide)).1, fun k lt =>
        cover.cache _ (hits_offset (a := vm + 416) lt)⟩).trans caches.2.2
  have cache {J : Word → Prop} {heap : Memory} (more : ∀ x, headless vm (taken vm pair K) x → J x ∧
      heap x = s.mem x) : readLE heap (vm + 96) 8 = r 17 :=
    (read_kept (keep := headless vm (taken vm pair K)) (fun x mem => (more x mem).2)
      ⟨(arrival.engine.read.field 96 8 (by decide)).1, fun k lt =>
        cover.first _ (by
          have := hits_offset (a := vm) (n := 128) (i := 96 + k) (by omega)
          rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this)⟩).trans caches.2.1
  exact {
    program := {
      segwit := fun J heap more => {
        tools := A.hasher.now (after more).1 (after more).2
        amount := (congrArg UInt64.ofBitVec (amount more)).trans A.amount
        present := (cache more).trans_ne present
        hashes := by
          change CachedHashes _ _ (readLE heap (vm + 96) 8) _
          rw [cache more]
          exact hashes.now (fun x mem => ⟨mem.1, (after more).1 x mem.2⟩) fun x mem =>
            (after more).2 x mem.2
        cached := A.cached }
      serves := fun J heap more => A.serves.now (fun x mem => ⟨mem.1, (after more).1 x mem.2⟩)
        fun x mem => (after more).2 x mem.2
      price := A.price }
    toProgramCallNeeds := h.call_needs A ret arrival wide }

/-- The new engine leads to the witness of the input. -/
theorem witness_slice
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
    (A : ProgramCaller p lib H V E I m r ctx i wit items space e sum inner need deep big)
    (ret : Built hash g rest p live respond old vm pair main alt r m at_.script (word sig.length)
      at_.cap s) (arrival : Arrival p H a (r 27) K vm pair main alt s.mem)
    (wide : ∀ x, I x → K x := by exact fun _ mem => mem) :
    InputSlice p vm i wit items.length space (taken vm pair K) s.mem := by
  have checks := (h.inside ret arrival wide (taken_covers wide)).checks
  have seen : Span (Seen p (taken vm pair K)) (vm + 72) 8 :=
    ⟨checks.own.1.1, fun k lt => ⟨(arrival.engine.read.field 72 8 (by decide)).2 k lt,
      checks.own.1.2 k lt⟩⟩
  refine ⟨checks.tx, checks.lined, ⟨seen, checks.index.1,
    (BitVec.add_assoc vm 8 8 : vm + 8 + 8 = vm + 16) ▸ checks.index.2.2⟩, ?_⟩
  have kept (x : Word) (seen : Seen p I x) : s.mem x = m x := h.same ret x seen.2
  have lt : i < Spend.TxRead.count m (r 13 + 8) := by
    have fits := at_.fits
    have := at_.valid
    rw [Spend.TxRead.count, show r 13 + 8 + 8 = r 13 + 16 from BitVec.add_assoc _ 8 8,
      at_.size.2.2, word, BitVec.toNat_ofNat]
    omega
  have row : Spend.TxRead.entry s.mem (vm + 16) i = Spend.TxRead.entry m (r 13 + 8) i := by
    rw [Spend.TxRead.entry, Spend.TxRead.entry,
      show readLE s.mem (vm + 16) 8 = readLE m (r 13 + 8) 8 from ret.fields.tx 1]
    exact read_kept kept (h.spans.ins.field (8 * i) 8 (by omega))
  rw [row]
  have slice := (h.spans.input i lt).field 64 24 (by decide)
  exact ⟨(read_kept kept (slice.field 0 8 (by decide))).trans A.slice.1,
    (read_kept kept (slice.field 8 8 (by decide))).trans A.slice.2.1,
    (read_kept kept (slice.field 16 8 (by decide))).trans A.slice.2.2⟩

end EngineCaller

end BtcLean.Impl.ISA.RV64.NewEngine
