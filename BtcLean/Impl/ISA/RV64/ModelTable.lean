import BtcLean.Impl.ISA.RV64.EngineTaprootCaller
import BtcLean.Impl.ISA.RV64.ModelEntry
import BtcLean.Impl.ISA.RV64.ModelSourced

/-!
  # The table of spent outputs as an input of Execute in the example on RV64

  Checked claims:
  * With the answers for the spent output, at most 6081 words and the table are in use when
    NewEngine returns.
  * The entry of the signed input can be an input of Execute, and the heap and the stack are
    ready.
  * A table at any new place, together with the cached hashes and the transaction, gives the
    arguments of the signature hash for every hash type.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State storeLE readLE_store64)
open BtcLean.Impl.ISA.Loop (Arrival)
open BtcLean.Impl.ISA.RV64.NewEngine hiding Seen
open BtcLean.Impl.ISA.RV64.Runtime (fetchBase)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {c : Scene} {flags : Script.Flags} {amount link cap q : Word} {vm pair main alt : Word}
  {s : State} {depth most : Nat} {hash : Bool} {g : Fin 4 → Word} {coin : TxOut} {kind : UInt8}

/-- The answers for a redeem script and for the spent output take at most eleven words and the
table. -/
theorem sourcing_placed (l : c.Fits) :
    Placed c (fetching c flags amount link) (sourcing c flags amount link) (6081 + 2 ^ 15) := by
  intro vm pair main alt s t via rest
  rcases rest with rest | ⟨q, rest⟩
  · obtain ⟨place, used, valid⟩ := rest_place (start_used l) via rest
    exact ⟨place, by omega, valid⟩
  · obtain ⟨place, k, low, high, -, used, valid⟩ := sourced_place l via rest
    have := (input_count l).1
    exact ⟨place, by omega, valid⟩

/-- The input has an entry in the table. -/
theorem index_inside (l : c.Fits) : c.index < (word c.body.inputs.val.length).toNat ∧
    (word c.index).toNat = c.index := by
  have valid := (List.getElem?_eq_some_iff.mp l.selected).choose
  obtain ⟨few, size⟩ := input_count l
  rw [size, word, BitVec.toNat_ofNat]
  omega

/-- The entry of the signed input. -/
theorem cell_at (l : c.Fits) :
    cell (fetching c flags amount link) q = q + word (8 * c.index) := by
  have few := (input_count l).1
  have valid := (List.getElem?_eq_some_iff.mp l.selected).choose
  refine congrArg (q + ·) (BitVec.eq_of_toNat_eq ?_)
  change (word c.index <<< 3).toNat = _
  simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- After NewEngine the heap and the stack are ready for Execute, with the entry of the signed
input as an input. -/
theorem sourced_arrival (l : c.Fits) (small : depth ≤ 2 ^ 40)
    (ret : Built hash g (SourcedAt permissions live respond root c.start
        (fetching c flags amount link) (word c.body.inputs.val.length) 0x4000 fetchBase
        Scene.record q) permissions live respond root vm pair main alt
      (fetching c flags amount link) c.start 0xc000 (word c.sig.length) cap s) :
    Arrival permissions arena.strict (seat depth) thread
        (withCell (fetching c flags amount link) q given) vm pair main alt s.mem ∧
      8 * (7 * 2 ^ 49 - 2 ^ 23 - (6081 + 2 ^ 15)) ≤ arena.strict.room s.mem := by
  obtain ⟨_, data⟩ := ret.data
  obtain ⟨mid, before, model, via, rest, -, step, -⟩ := ret
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, k, low, high, rfl, used, valid⟩ := sourced_place l via rest
  have few := (input_count l).1
  have inside := (List.getElem?_eq_some_iff.mp l.selected).choose
  have run : CheckedTrace permissions before s := .single step
  have now := frozen_used run
  refine ⟨arrival_within l small (by omega) (by omega) ⟨fun _ => .inl, fun x mem => ?_⟩
    (given_same data.kept), room_at (by omega) (valid_frozen run valid)⟩
  refine mem.imp_right fun hit => ?_
  have at_ : (spot k + word (8 * c.index)).toNat = 0x4000000 + 8 * k + 8 * c.index := by
    rw [BitVec.toNat_add, spot_nat (by omega), word, BitVec.toNat_ofNat]
    omega
  rw [cell_at l] at hit
  unfold Hits at hit
  rw [BitVec.toNat_sub, at_] at hit
  have := x.isLt
  omega

/-- The table with the record of the spent output holds the arguments of the signature hash,
wherever the runtime puts it. -/
theorem table_given (l : c.Fits) (paid : c.outs[c.index]? = some coin)
    (pk : c.pk = coin.scriptPubKey.code.val) (many : c.outs.length = c.body.inputs.val.length)
    (short : 520 ≤ most ∧ 400 + c.pk.length ≤ most)
    (new : Allocated permissions live (lookup root) q
      (8 * (word c.body.inputs.val.length).toNat)) :
    Taproot.Given permissions (withCell (fetching c flags amount link) q given)
      (storeLE 8 c.start (cell (fetching c flags amount link) q) Scene.record)
      (tableArgs (fetching c flags amount link) q (word c.body.inputs.val.length) kind) kind
      c.index c.outs most := by
  obtain ⟨lt, index⟩ := index_inside l
  have inside : (fetching c flags amount link 14).toNat <
      (word c.body.inputs.val.length).toNat := by
    change (word c.index).toNat < _
    rwa [index]
  have few := (input_count l)
  have away (x : Word) (mem : given x) : storeLE 8 c.start (cell (fetching c flags amount link) q)
      Scene.record x = c.start x := by
    refine ScriptHash.byte_of_read ((entry_apart new inside
      ⟨by have := x.isLt; omega, fun j hj => ?_⟩).read_store _ _)
    obtain rfl : j = 0 := by omega
    simpa using given_live mem
  have own : Span (Multisig.Seen permissions (withCell (fetching c flags amount link) q given))
      (cell (fetching c flags amount link) q) 8 := by
    have part := new.1.2.1.field (8 * c.index) 8 (by omega)
    rw [cell_at l]
    refine ⟨part.1, fun i hi => ⟨part.2 i hi, .inr ?_⟩⟩
    rw [cell_at l]
    change (_ + word i - _).toNat < 8
    rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
    omega
  have even : (cell (fetching c flags amount link) q).toNat % 8 = 0 := by
    have := new.2.2.1
    rw [cell_at l, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  obtain ⟨spans, lined, sized, whole, -⟩ := transaction l
  have wide := (spans.kept away).mono
    (Q := Multisig.Seen permissions (withCell (fetching c flags amount link) q given))
    fun x mem => ⟨given_readable mem, .inl mem⟩
  exact args_given l paid pk many (fun x mem => ⟨.inl mem, away x mem⟩) wide
    (Taproot.lined_kept lined spans away) (sized.kept away spans)
    ((spans.body away).trans whole) rfl rfl rfl ⟨lt, by change (word _).toNat < _; omega⟩
    (cell_at l).symm even own (readLE_store64 ..) short

end BtcLean.Impl.ISA.RV64.Model
