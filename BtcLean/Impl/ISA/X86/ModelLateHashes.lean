import BtcLean.Impl.ISA.Spend.MessageSizes
import BtcLean.Impl.ISA.X86.EngineLateCaller
import BtcLean.Impl.ISA.X86.ModelEngineNative
import BtcLean.Impl.ISA.X86.ModelFetcher
import BtcLean.Impl.ISA.X86.ModelLateServices
import BtcLean.Impl.ISA.X86.ModelWriters

/-!
  # A caller of btcd without cached hashes in the example on x86-64

  In the example memory the caller can also pass a nil pointer for the cached
  hashes. It then passes a fetcher, and NewEngine computes the hashes with the
  linked code. This module treats a fetcher that returns the same record for every
  outpoint, so the transaction has one input. It can have any outputs that fit.

  Checked claims:
  * The memory and the library of the example have the code and the services that
    NewEngine needs for the hashes, for each fetcher that finds the spent outputs.
  * With the fetcher for one output, they meet every premise about such a caller.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.KeyFixture (Around record table)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.SigHashes (OutputAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.WitnessFixture (Room)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)
open BtcLean.Impl.ISA.X86.Taproot
open BtcLean.Serialize

set_option maxRecDepth 65536

variable {body : TxBody} {i depth room most bulk cost : Nat} {input : TxIn} {sig pk : List UInt8}
  {items : List (List UInt8)} {flags : Script.Flags} {amount : Word} {f : Flags} {out : TxOut}
  {given : Given} {itab obj method : Word} {answer : OutPoint → Option TxOut} {outs : List TxOut}
  {sc : Word}

/-- The longest message that NewEngine hashes in the example. All outputs together are shorter. -/
def lateLimit : Nat := 2 ^ 22

/-- The caller passes a fetcher for one spent output. -/
abbrev lateGiven (out : TxOut) : Given := .one ([out], out.value.toBitVec)

private theorem hashes_sub : ∀ t ∈ SigHashes.texts, t ∈ code := by
  unfold SigHashes.texts
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [code, caching, native, keySpend, OpCheckSig.texts, HashDriver.texts, Wire.texts,
      Wire.lendTexts, Wire.tagTexts]

/-- What NewEngine relies on contains the record of the spent output. -/
private theorem around : Around ledge (Seen permissions (Lasting Relied old)) := fun x lo hi => by
  rw [show ledge.toNat = 0x7e0000000000 from rfl] at lo hi
  exact ⟨show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega, relied_high (by omega)⟩

/-- The object of the fetcher is the record of the spent output. -/
theorem stocked_record (l : Fits body i input sig pk) (r : Room ledge items)
    (right : out.scriptPubKey.code.val = pk) :
    OutputAt (Seen permissions (Lasting Relied old))
      (stocked body i input sig pk items (lateGiven out)) (record ledge) out lateLimit := by
  have long := l.pkSmall
  have there := coined_installed (m := Segment.loadWith (start body i input sig pk)
    (WitnessFixture.parts ledge body items)) (body := body) (outs := [out])
    (amount := out.value.toBitVec) (size := word pk.length) r
  have held : ISA.Taproot.SpentAt (Seen permissions (Lasting Relied old))
      (stocked body i input sig pk items (lateGiven out)) (record ledge) out lateLimit := by
    refine KeyFixture.spent_at (script := 0x9000) r (by rw [right]; exact there) around ?_
      (fun j lt => ?_) ?_
    · rw [right]
      exact (Low.held (a := 0x9000) (.inl ⟨by decide, by change 0x9000 + _ ≤ _; omega⟩)).mono
        fun _ h => ⟨h.1, lasting_relied h.2⟩
    · simp only [right] at lt ⊢
      have at_ : ((0x9000 : Word) + word j).toNat = 0x9000 + j := by
        rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
        change (0x9000 + _) % _ = _
        omega
      exact ((stocked_same r (by omega) (by omega)).trans (ite_eq_left (by omega))).trans
        (Spend.SplitFixture.lockingWith l.front j lt)
    · rw [right, lateLimit]
      omega
  exact ⟨held, held.room⟩

/-- The code and the services of the functions that hash the parts of a transaction. A message has
at most `most` bytes. -/
theorem hash_tools (l : Fits body i input sig pk) (r : Room ledge items) (small : most < 2 ^ 58) :
    SigHashes.Tools permissions (Services.loopLibrary arena) heap (Lasting Relied old)
      (stocked body i input sig pk items given) costs.stack (fare most) most := by
  have runtime := (Services.loop_services (p := permissions) usable costs.stack).guarded
  have signing := runtime.signing (Lasting Relied old) (stocked body i input sig pk items given)
  have kept (x : Word) (h : Rooted x) := stocked_root (body := body) (i := i) (input := input)
    (sig := sig) (pk := pk) (given := given) r h
  have sub : ∀ x, Rooted x → Lasting Relied old x := fun x h => (kept x h).1
  have same := fun x h => (kept x h).2
  have const {t : Word × Array (BitVec 8)} (mem : t ∈ data) :
      Constant permissions (Lasting Relied old) (stocked body i input sig pk items given) t :=
    (constant_root l mem).steady kept
  exact {
    user := user
    texts := fun t mem => (linked_root l (hashes_sub t mem)).steady kept
    constants := by
      simp only [SigHashes.constants, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
        implies_true, and_true]
      exact ⟨const (by simp [data, descriptors]), const (by simp [data, keyConstants])⟩
    makes := signing.makes .buffer
    writers := (writers_run l small).widen sub same
    sums := (writes_run l small (by decide) (by unfold fare; omega)).widen sub same
    amounts := (amounts_run l small (by decide) (by unfold fare; omega)).widen sub same
    sha := runtime.sums.deeper le_rfl ((charge_le 32).trans (by unfold fare; omega))
    short := small.trans (by decide) }

/-- The code and the services of newTxSigHashes. -/
theorem stocked_tools (l : Fits body i input sig pk) (r : Room ledge items) (small : most < 2 ^ 58)
    (wide : bulk < 2 ^ 58) :
    SigHashes.BodyTools permissions (Services.loopLibrary arena) heap (Lasting Relied old)
      (stocked body i input sig pk items given) costs.stack (fare most) most (fare bulk) bulk := by
  have kept (x : Word) (h : Rooted x) := stocked_root (body := body) (i := i) (input := input)
    (sig := sig) (pk := pk) (given := given) r h
  have text {t : Word × Array (BitVec 8)} (mem : t ∈ code) :
      Linked permissions (Lasting Relied old) (stocked body i input sig pk items given) t :=
    (linked_root l mem).steady kept
  exact {
    tools := hash_tools l r small
    wide := hash_tools l r wide
    code := text (by simp [code, caching])
    compares := ⟨text (by simp [code, OpCheckSig.texts]), text (by simp [code, OpCheckSig.texts])⟩
    type := (constant_root l (by simp [data, descriptors, SigHashes.hashesType])).steady kept
    makes := (Services.makes_hashes usable).guarded }

/-- The example has the supplies for a caller without cached hashes. The method of its fetcher finds
the spent outputs. -/
theorem hash_supplies (l : Fits body i input sig pk) (r : Room ledge items) (wide : bulk < 2 ^ 58)
    (some' : itab ≠ 0)
    (slot : Span (Seen permissions (Lasting Relied old)) (itab + 24) 8 ∧
      readLE (stocked body i input sig pk items given) (itab + 24) 8 = method ∧
        method.toNat < 2 ^ 47)
    (fetches : FetchAll.Fetches permissions (Services.loopLibrary arena) heap (Lasting Relied old)
      (stocked body i input sig pk items given) costs.stack (fare lateLimit) lateLimit method obj
      answer)
    (found : outs.map some = body.inputs.val.map (answer ·.prevout))
    (scripts : (encodeElems (outs.map TxOut.scriptPubKey)).length ≤ bulk) :
    HashSupplies permissions (Services.loopLibrary arena) heap (Lasting Relied old)
      (stocked body i input sig pk items given) costs.stack (fare lateLimit) lateLimit (fare bulk)
      bulk 0x2000 itab obj method answer outs := by
  obtain ⟨spans, sized, aligned, same, -⟩ := stocked_posted (given := given) l r
  have signing := (Services.loop_services (p := permissions) usable costs.stack).guarded.signing
    (Lasting Relied old) (stocked body i input sig pk items given)
  have quiet := ((loop_image_root l).steady fun _ h =>
    stocked_root (given := given) r h).signing.opcodes
  have text {t : Word × Array (BitVec 8)} (mem : t ∈ code) := (linked_root l mem).steady fun _ h =>
    stocked_root (given := given) r h
  have few : outs.length ≤ 2 ^ 15 := by
    have := congrArg List.length found
    rw [List.length_map, List.length_map] at this
    exact this.trans_le l.bounds.inputs
  exact {
    given := {
      user := user
      code := text (by simp [code, caching])
      barrier := ⟨quiet.barrier, quiet.off⟩
      whole := ⟨spans, sized.full, sized.short.trans (by decide)⟩
      some := some'
      slot := slot
      fetches := fetches
      found := by rw [same]; exact found }
    slices := signing.slices
    make := text (by simp [code, Wire.lendTexts])
    type := (constant_root l (by simp [data, OpCheckSig.tables, GoElement.base,
      GoElement.image])).steady fun _ h => stocked_root (given := given) r h
    tools := stocked_tools l r (by decide) wide
    engine := text (by simp [code, engine])
    lined := aligned
    outputs := by
      rw [same]
      exact l.bounds.output_bytes
    points := by
      rw [SigHashes.points, same]
      exact l.bounds.point_bytes
    numbers := by
      rw [SigHashes.numbers, same]
      exact l.bounds.number_bytes
    amounts := Spend.amount_bytes few
    scripts := scripts }

/-- The heap that NewEngine takes for the spent outputs and the hashes. -/
theorem late_cost_le {fee dear ins outs : Nat} :
    lateCost heap fee dear ins outs ≤
      1000 + 8 * ins + 5 * (ins * fee) + ins * dear + outs * fee := by
  have a := charge_le (8 * ins)
  have b := charge_le 256
  have c := charge_le 40
  have twice : ins * (fee + fee) = ins * fee + ins * fee := Nat.mul_add _ _ _
  unfold lateCost FetchAll.fetchCost SigHashes.fullCost SigHashes.baseCost SigHashes.extraCost
    SigHashes.prevsCost SigHashes.seqsCost SigHashes.outputsCost
  rw [twice]
  generalize heap.charge (8 * ins) = x, heap.charge 256 = y, heap.charge 40 = z, ins * fee = u,
    ins * dear = v, outs * fee = w at *
  omega

/-- The example meets every premise about a caller without cached hashes, if its fetcher finds the
spent outputs and the heap covers the cost. -/
theorem late_given (l : Fits body i input sig pk) (r : Room ledge items)
    (h : HashSupplies permissions (Services.loopLibrary arena) heap (Lasting Relied old)
      (stocked body i input sig pk items given) costs.stack (fare lateLimit) lateLimit (fare bulk)
      bulk 0x2000 itab obj method answer outs)
    (args : readLE (stocked body i input sig pk items given) (old + 208) 8 = itab ∧
      readLE (stocked body i input sig pk items given) (old + 216) 8 = obj)
    (enough : lateCost heap (fare lateLimit) (fare bulk) outs.length body.outputs.val.length ≤ cost)
    (deep : 1296 ≤ depth) (small : depth ≤ 2 ^ 40)
    (rich : cost + room ≤ 8 * (0xf1fff800000 - 6081)) :
    HashesLate permissions (Services.loopLibrary arena) Relied (Lasting Relied old) respond heap
      (seat depth) room (stocked body i input sig pk items given)
      (asking flags i pk amount 0 sc) f old 0 outs costs.stack (fare lateLimit) lateLimit
      (fare bulk) bulk method answer where
  nil := rfl
  supplies := by
    obtain ⟨one, two⟩ := args
    rw [← one, ← two] at h
    exact h
  deep := ⟨deep, by decide⟩
  top := le_rfl
  later vm pair main alt s w via rest same := by
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, count, cached⟩ :=
      stacks_place (stocked_used l r) via fun _ => relied_busy
    obtain ⟨range, cached⟩ := rest_place rest count cached
    have held : Span (Lasting Relied old) (thread + 16) 8 :=
      guard_held.mono fun _ => lasting_relied
    refine ⟨kept_arrival small range.1 ((TxRead.Spans.keep same held).trans (stocked_guard l r))
      held fun x mine => ⟨(relied_place mine).1.imp_right .inr, (relied_place mine).2⟩, ?_⟩
    have outputs : TxRead.count (stocked body i input sig pk items given)
        (asking flags i pk amount 0 sc 7 + 32) = body.outputs.val.length := by
      obtain ⟨-, -, -, eq, -⟩ := stocked_posted (given := given) l r
      have := TxRead.body_outputs (m := stocked body i input sig pk items given) (base := 0x2000)
      rw [eq] at this
      exact this.symm
    have all : cost + room ≤ 8 * (0xf1fff800000 - arena.used w.mem) := by
      have := range.2
      omega
    rw [outputs, heap, GoHeap.guarded_room cached, ← heap]
    exact (Nat.add_le_add_right enough room).trans all

/-- The example has the supplies for a caller with the fetcher for one output. -/
theorem stocked_supplies (l : Fits body i input sig pk) (r : Room ledge items)
    (single : body.inputs.val.length = 1) (right : out.scriptPubKey.code.val = pk) :
    HashSupplies permissions (Services.loopLibrary arena) heap (Lasting Relied old)
      (stocked body i input sig pk items (lateGiven out)) costs.stack (fare lateLimit) lateLimit
      (fare lateLimit) lateLimit 0x2000 (table ledge) (record ledge) Services.fetchAt
      (fun _ => some out) [out] := by
  have there := coined_installed (m := Segment.loadWith (start body i input sig pk)
    (WitnessFixture.parts ledge body items)) (body := body) (outs := [out])
    (amount := out.value.toBitVec) (size := word pk.length) r
  obtain ⟨one, eq⟩ := List.length_eq_one_iff.mp single
  have short := l.pkSmall
  refine hash_supplies l r (by decide) (by decide) ⟨interval (by decide) fun x lo hi =>
      around x (Nat.le_trans (by decide) lo) (hi.trans_le (by decide)),
      KeyFixture.method_at there, by decide⟩ (Services.fetches_record (stocked_record l r right))
    (by rw [eq]; rfl) ((Spend.scripts_bytes (n := pk.length) ?_).trans ?_)
  · simp [right]
  · rw [lateLimit]
    simp only [List.length_singleton]
    omega

/-- The example meets every premise about a caller without cached hashes that spends one output. -/
theorem stocked_late (l : Fits body i input sig pk) (r : Room ledge items)
    (single : body.inputs.val.length = 1) (right : out.scriptPubKey.code.val = pk)
    (deep : 1296 ≤ depth) (small : depth ≤ 2 ^ 40)
    (rich : 9 * 10 ^ 12 + room ≤ 8 * (0xf1fff800000 - 6081)) :
    HashesLate permissions (Services.loopLibrary arena) Relied (Lasting Relied old) respond heap
      (seat depth) room (stocked body i input sig pk items (lateGiven out))
      (asking flags i pk amount 0 sc) f old 0 [out] costs.stack (fare lateLimit) lateLimit
      (fare lateLimit) lateLimit Services.fetchAt fun _ => some out := by
  refine late_given l r (stocked_supplies l r single right) (coined_fetcher r)
    (late_cost_le.trans ?_) deep small rich
  have few := l.bounds.outputs
  have cost : fare lateLimit = 33587236 := by decide
  rw [cost, List.length_singleton]
  omega

end BtcLean.Impl.ISA.X86.Model
