import BtcLean.Impl.ISA.RV64.FetchAllRun
import BtcLean.Impl.ISA.RV64.GoRuntimeLinked
import BtcLean.Impl.ISA.RV64.SigHashesBodyTools

/-!
  # One library meets the contracts of newTxSigHashes on RV64

  NewEngine computes the signature hashes itself if its caller passes none. It
  then calls the caller's fetcher for every input, the allocator, the wire
  writers and SHA-256.

  Checked claims:
  * The library makes the table of the spent outputs and the record of the
    hashes.
  * A fetcher that holds the records of all spent outputs finds the output of
    every input, if no two inputs spend the same outpoint.
  * The library and the linked writers serve the functions that hash the parts of a
    transaction.
-/

namespace BtcLean.Impl.ISA.RV64.Runtime

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.SigHashes
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.SigHashes (hashesType)

variable {own : Library} {p : Permissions} {A : GoBump writerAssert} {I : Word → Prop}
  {start m : Memory} {s : State} {depth fee most : Nat} {tx obj : Word} {outs : List TxOut}

/-- The library makes the table of the spent outputs. -/
theorem lists (u : Usable p A) : FetchAll.MakesRows p (library own p A) A.strict depth := by
  intro n I start s e type _ _ _ cap few room
  obtain ⟨lined, read, write, fresh, live, -, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := [(s.regs 2 + 8, 24)]) u room fun _ => 0
  refine answerTake u (plan_slice e.pc ?_) room
    ⟨⟨rfl, rfl, rfl⟩, ⟨fun _ => lined, read, write, fresh, live⟩, effect⟩
  rw [type, cap, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rfl

/-- The library makes the record of the hashes. -/
theorem hashed (u : Usable p A) :
    RV64.SigHashes.Allocates p (library own p A) A.strict depth hashesType 256 := by
  intro I start s e type _ _ room
  have eq := plan_object (A := A) (n := 256) e.pc (by rw [type]; decide)
  obtain ⟨lined, read, write, fresh, live, bytes, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := [(s.regs 2 + 8, 8)]) u room fun _ => 0
  exact answerTake u eq room
    ⟨⟨rfl, rfl, rfl⟩, fun _ => lined, read, write, fresh, live, bytes, effect⟩

/-- The fetcher finds the output that an input spends. -/
theorem finds (whole : RV64.SigHashes.Tx p I start tx)
    (slot : Span (fun x => p.readable x ∧ I x) obj 8 ∧ readLE start obj 8 = tx)
    (size : outs.length = (TxRead.body start tx).inputs.val.length)
    (records : ∀ k (lt : k < outs.length), OutputAt (fun x => p.readable x ∧ I x) start
      (obj + 8 + word (32 * k)) outs[k] most) :
    FetchAll.Fetches p (library own p A) A.strict I start depth fee most searchBase obj fun point =>
      outs[((TxRead.body start tx).inputs.val.map TxIn.prevout).idxOf point]? := by
  intro s out e self found _
  have body := whole.same e.frame
  have ptr : readLE s.mem obj 8 = tx :=
    (TxRead.Spans.keep (fun x mem => e.frame.same x mem.2) slot.1).trans slot.2
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp found
  generalize key : ((TxRead.body start tx).inputs.val.map TxIn.prevout).idxOf
    (pointAt s.mem (s.regs 2 + 8)) = k at lt
  have eq : plan A s = some (0, ret s (obj + 8 + word (32 * k)) 0 0 s.mem) := by
    unfold plan
    dsimp only
    rw [e.pc]
    simp (decide := true) only [ite_false, ite_true]
    rw [search, self, ptr, body, key, ite_eq_left (by rw [List.length_map, ← size]; exact lt)]
  refine answer eq free kept_same ⟨⟨rfl, rfl, rfl⟩, ?_,
    GoEffect.refl.weaken (Nat.zero_le _)⟩
  exact (records k lt).kept fun x mem => ⟨⟨mem.1, .inl mem.2⟩, e.frame.same x mem.2⟩

/-- The library serves newTxSigHashes, if the code and the constants are loaded. The linked
writers then append to the buffers. -/
theorem computes (u : Usable p A) (runs : Performs own p A.strict) (small : most < 2 ^ 58)
    (deep : 840 ≤ depth) (price : fare most ≤ fee) (linked : Linkage p I m)
    (texts : ∀ t ∈ (RV64.SigHashes.body, btcdRV64NewTxSigHashesBody) :: RV64.SigHashes.texts,
      Linked p I m t)
    (constants : ∀ t ∈ hashesType :: RV64.SigHashes.constants, Constant p I m t)
    (compares : RV64.SigHashes.Compares p I m) :
    RV64.SigHashes.BodyTools p (library own p A) A.strict I m depth fee most := by
  have room : 4 * most + 8207 ≤ fee ∧ A.strict.charge 32 ≤ fee := by
    unfold fare at price
    exact ⟨by omega, show 32 ≤ fee by omega⟩
  exact {
    tools := {
      texts := fun t mem => texts t (.tail _ mem)
      constants := fun t mem => constants t (.tail _ mem)
      makes := fun I start s e type => makes u .buffer I start s e type
      writers := linked.writers u small (by omega) price
      sums := linked.writes u small (by omega) (by omega)
      amounts := linked.amounts u small (by omega) room.1
      sha := (sha u (by omega) runs room.2).toShaCalls
      short := by omega }
    code := texts _ (.head _)
    compares := compares
    type := constants _ (.head _)
    makes := hashed u }

end BtcLean.Impl.ISA.RV64.Runtime
