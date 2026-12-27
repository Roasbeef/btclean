import BtcLean.Impl.ISA.RV64.KeyPathCarry
import BtcLean.Impl.ISA.RV64.ModelEntry
import BtcLean.Impl.ISA.RV64.ModelFetcher

/-!
  # The heap after a lookup of the spent output in the example on RV64

  Checked claims:
  * With a fetcher, NewEngine leaves the engine, the list of scripts and both stacks at
    the same places as without one. The table of spent outputs follows them.
  * The heap and the stack are then ready for Execute, and the table can be an input of
    Execute.
  * The new engine holds the arguments of the signature hash for every hash type.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Loop (Arrival LeafBase)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64.NewEngine hiding Seen
open BtcLean.Impl.ISA.RV64.Runtime (fetchBase)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

variable {c : Scene} {flags : Script.Flags} {amount link script cap ver size row q : Word}
  {vm pair main alt : Word} {s : State} {n depth most : Nat} {J I : Word → Prop} {coin : TxOut}
  {spend : SpendContext} {m : Memory}

/-- NewEngine returned in the example after it asked the fetcher for the spent output. -/
abbrev Looked (c : Scene) (flags : Script.Flags) (amount link vm pair main alt script cap ver size
    row q : Word) (s : State) : Prop :=
  ReturnedFetched permissions live respond root vm pair main alt (fetching c flags amount link)
    c.start script cap ver size (word c.body.inputs.val.length) row fetchBase Scene.record q s

private theorem few_inputs (l : c.Fits) : c.body.inputs.val.length ≤ 2 ^ 40 ∧
    (word c.body.inputs.val.length).toNat = c.body.inputs.val.length := by
  have few := l.bounds.inputs
  rw [word, BitVec.toNat_ofNat]
  omega

/-- The five objects follow each other. -/
theorem looked_place (l : c.Fits)
    (ret : Looked c flags amount link vm pair main alt script cap ver size row q s) :
    (vm = spot 0 ∧ pair = spot 55 ∧ main = spot 61 ∧ alt = spot 3070 ∧ q = spot 6070) ∧
      arena.used s.mem = 6070 + c.body.inputs.val.length ∧ arena.Valid s.mem := by
  obtain ⟨few, size⟩ := few_inputs l
  obtain ⟨mid, u, before, via, table, fetched, -, step, -, -⟩ := ret
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, used, -⟩ := stacks_place (start_used l) via
  obtain ⟨rfl, next, valid⟩ := table_place table used (by omega)
  obtain ⟨last, valid⟩ := fetch_place fetched next valid
  have run : CheckedTrace permissions before s := .single step
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, by rw [frozen_used run, last, size], valid_frozen run valid⟩

/-- NewEngine changes no input. -/
theorem looked_same
    (ret : Looked c flags amount link vm pair main alt script cap ver size row q s) :
    ∀ x, given x → s.mem x = c.start x := by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, data⟩, -⟩ := ret
  exact given_same data.kept

/-- After NewEngine the heap and the stack are ready for Execute, with the table of spent
outputs as an input. -/
theorem looked_arrival (l : c.Fits) (small : depth ≤ 2 ^ 40)
    (ret : Looked c flags amount link vm pair main alt script cap ver size row q s)
    (sub : ∀ x, given x → J x)
    (table : ∀ x, J x → given x ∨ Hits (q, 8 * c.body.inputs.val.length) x) :
    Arrival permissions arena.strict (seat depth) thread J vm pair main alt s.mem ∧
      8 * (7 * 2 ^ 40 - 2 ^ 23 - (6070 + c.body.inputs.val.length)) ≤ arena.strict.room s.mem := by
  obtain ⟨few, -⟩ := few_inputs l
  have same := looked_same ret
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, used, valid⟩ := looked_place l ret
  refine ⟨arrival_within l small (by omega) (by omega) ⟨sub, fun x mem => ?_⟩ same,
    room_at used.le valid⟩
  refine (table x mem).imp_right fun hit => ?_
  unfold Hits at hit
  rw [BitVec.toNat_sub, spot_nat (by decide)] at hit
  have := x.isLt
  omega

/-- The new engine holds the arguments of the signature hash. The memory `m` can be a later
one that keeps the inputs, the fixed words of the engine and the entry of the table. -/
theorem looked_base (l : c.Fits) (paid : c.outs[c.index]? = some coin)
    (pk : c.pk = coin.scriptPubKey.code.val) (outs : spend.spentOutputs = c.outs)
    (many : c.outs.length = c.body.inputs.val.length) (body : spend.tx.body = c.body)
    (index : spend.index = c.index)
    (ret : Looked c flags amount link vm pair main alt script cap ver size row q s)
    (given_ : ∀ x, given x → I x ∧ m x = s.mem x)
    (engine : ∀ x, Hits (vm, 128) x → I x ∧ m x = s.mem x)
    (table : ∀ x, Hits (cell (fetching c flags amount link) q, 8) x → I x ∧ m x = s.mem x)
    (short : 520 ≤ most ∧ 400 + c.pk.length ≤ most) :
    LeafBase permissions I m vm spend most := by
  obtain ⟨few, total⟩ := few_inputs l
  have valid := (List.getElem?_eq_some_iff.mp l.selected).choose
  have same := looked_same ret
  obtain ⟨⟨rfl, -, -, -, rfl⟩, -, -⟩ := looked_place l ret
  obtain ⟨-, -, -, -, -, -, -, -, ok, answer⟩ := ret
  have keep (x : Word) (mem : given x) : I x ∧ m x = c.start x :=
    ⟨(given_ x mem).1, (given_ x mem).2.trans (same x mem)⟩
  -- The fixed words of the engine.
  have hits (off k : Nat) (fits : off + k ≤ 128) : ∀ i < k,
      Hits (spot 0, 128) (spot 0 + word off + word i) := fun i lt => by
    change (spot 0 + word off + word i - spot 0).toNat < 128
    rw [show spot 0 + word off + word i - spot 0 = word (off + i) by
      rw [word, word, word, BitVec.ofNat_add]; bv_omega, word, BitVec.toNat_ofNat]
    omega
  have at_ (off : Nat) (fits : off ≤ 128) : (spot 0 + word off).toNat = 0x4000000 + off := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, show (spot 0).toNat = 0x4000000 from rfl]
    omega
  have read (off : Nat) (fits : off + 8 ≤ 128) :
      readLE m (spot 0 + word off) 8 = readLE s.mem (spot 0 + word off) 8 :=
    Spend.TxRead.Spans.keep (P := fun x => m x = s.mem x) (fun _ => id)
      ⟨by have := at_ off (by omega); omega, fun i lt => (engine _ (hits off 8 fits i lt)).2⟩
  have seen (off k : Nat) (fits : off + k ≤ 128) :
      Span (Seen permissions I) (spot 0 + word off) k := by
    have := at_ off (by omega)
    exact ⟨by omega, fun i lt => ⟨(readable_from (n := k) (by omega) (by omega)).2 i lt,
      (engine _ (hits off k fits i lt)).1⟩⟩
  obtain ⟨-, place, nocache, hashes, -, copied⟩ := ok.arguments
  obtain ⟨start, length, -⟩ := ok.lookup
  -- The entry of the checked input.
  have slot : cell (fetching c flags amount link) (spot 6070) =
      spot 6070 + word (8 * c.index) := congrArg (spot 6070 + ·) (BitVec.eq_of_toNat_eq (by
    change (word c.index <<< 3).toNat = _
    simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega))
  have here : (cell (fetching c flags amount link) (spot 6070)).toNat =
      0x4000000 + 8 * (6070 + c.index) := by
    rw [slot, BitVec.toNat_add, spot_nat (by decide), word, BitVec.toNat_ofNat]
    omega
  have own (i : Nat) (lt : i < 8) : Hits (cell (fetching c flags amount link) (spot 6070), 8)
      (cell (fetching c flags amount link) (spot 6070) + word i) := by
    change (_ + word i - _).toNat < 8
    rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
    omega
  -- The transaction.
  obtain ⟨spans, lined, sized, whole, -⟩ := transaction l
  have old (x : Word) (mem : given x) := (keep x mem).2
  have header : Spend.TxRead.SameHeader m 0x2000 (spot 0 + 8) := fun k => by
    have lt := k.isLt
    refine Eq.trans ?_ (Spend.TxRead.Spans.keep old
      (spans.header.field (8 * k.val) 8 (by omega))).symm
    rw [BitVec.add_assoc, show (8 : Word) + BitVec.ofNat 64 (8 * k.val) = word (8 + 8 * k.val)
      from (BitVec.ofNat_add 8 (8 * k.val)).symm]
    exact (read _ (by omega)).trans (copied k)
  have wide := (spans.kept old).mono (Q := Seen permissions I)
    fun x mem => ⟨given_readable mem, (keep x mem).1⟩
  exact leaf_base l paid pk outs many body index keep (header.spans wide (seen 8 64 (by decide)))
    (header.aligned (Taproot.lined_kept lined spans old) (by decide))
    (header.sized (sized.kept old spans))
    (header.body.trans ((spans.body old).trans whole)) (seen 72 56 (by decide))
    ((read 72 (by decide)).trans place) ((read 88 (by decide)).trans nocache)
    ((read 96 (by decide)).trans hashes)
    (by
      have size : (readLE m (spot 0 + 112) 8).toNat = c.body.inputs.val.length :=
        (congrArg BitVec.toNat ((read 112 (by decide)).trans length)).trans total
      rw [size]
      omega)
    ((congrArg (· + word (8 * c.index)) ((read 104 (by decide)).trans start)).trans slot.symm)
    (by omega)
    ⟨by omega, fun i lt => ⟨(readable_from (n := 8) (by omega) (by omega)).2 i lt,
      (table _ (own i lt)).1⟩⟩
    ((Spend.TxRead.Spans.keep (P := fun x => m x = s.mem x) (fun _ => id)
      ⟨by omega, fun i lt => (table _ (own i lt)).2⟩).trans answer) short

end BtcLean.Impl.ISA.RV64.Model
