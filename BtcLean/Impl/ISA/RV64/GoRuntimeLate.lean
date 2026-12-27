import BtcLean.Impl.ISA.RV64.FetchAllRun
import BtcLean.Impl.ISA.RV64.GoRuntimeBuffer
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
  * The library serves the writers and the hash functions.
-/

namespace BtcLean.Impl.ISA.RV64.Runtime

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.SigHashes
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.SigHashes (bufferType hashesType int64Type)

variable {p : Permissions} {A : GoBump writerAssert} {I K : Word → Prop} {start m : Memory}
  {s : State} {depth fee most : Nat} {tx obj : Word} {outs : List TxOut}

/-- The library makes the table of the spent outputs. -/
theorem lists (u : Usable p A) : FetchAll.MakesRows p (library A) A.strict depth := by
  intro n I start s e type _ _ _ cap few room
  obtain ⟨lined, read, write, fresh, live, -, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := [(s.regs 2 + 8, 24)]) u room fun _ => 0
  refine answerTake (plan_slice e.pc ?_) room
    ⟨⟨rfl, rfl, rfl⟩, ⟨fun _ => lined, read, write, fresh, live⟩, effect⟩
  rw [type, cap, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rfl

/-- The library makes the record of the hashes. -/
theorem hashed (u : Usable p A) :
    RV64.SigHashes.Allocates p (library A) A.strict depth hashesType 256 := by
  intro I start s e type _ _ room
  have eq := plan_object (A := A) (n := 256) e.pc (by rw [type]; decide)
  obtain ⟨lined, read, write, fresh, live, bytes, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := [(s.regs 2 + 8, 8)]) u room fun _ => 0
  exact answerTake eq room
    ⟨⟨rfl, rfl, rfl⟩, fun _ => lined, read, write, fresh, live, bytes, effect⟩

/-- The fetcher finds the output that an input spends. -/
theorem finds (whole : RV64.SigHashes.Tx p I start tx)
    (slot : Span (fun x => p.readable x ∧ I x) obj 8 ∧ readLE start obj 8 = tx)
    (size : outs.length = (TxRead.body start tx).inputs.val.length)
    (records : ∀ k (lt : k < outs.length), OutputAt (fun x => p.readable x ∧ I x) start
      (obj + 8 + word (32 * k)) outs[k] most) :
    FetchAll.Fetches p (library A) A.strict I start depth fee most searchBase obj fun point =>
      outs[((TxRead.body start tx).inputs.val.map TxIn.prevout).idxOf point]? := by
  intro s out e self found _
  have body := whole.same e.frame
  have ptr : readLE s.mem obj 8 = tx :=
    (TxRead.Spans.keep (fun x mem => e.frame.same x mem.2) slot.1).trans slot.2
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp found
  generalize key : ((TxRead.body start tx).inputs.val.map TxIn.prevout).idxOf
    (pointAt s.mem (s.regs 2 + 8)) = k at lt
  have eq : plan A s = (0, ret s (obj + 8 + word (32 * k)) 0 0 s.mem) := by
    unfold plan
    dsimp only
    rw [e.pc]
    simp (decide := true) only [ite_false, ite_true]
    rw [search, self, ptr, body, key, ite_eq_left (by rw [List.length_map, ← size]; exact lt)]
  refine answer eq free (.inl fun _ _ => rfl) ⟨⟨rfl, rfl, rfl⟩, ?_,
    GoEffect.refl.weaken (Nat.zero_le _)⟩
  exact (records k lt).kept fun x mem => ⟨⟨mem.1, .inl mem.2⟩, e.frame.same x mem.2⟩

/-- A call of the library that has an answer leads to every such state. -/
private theorem called {result : State → Prop} (h : Answers (library A) s result) :
    Served p (library A) result s :=
  .call h.1 h.2.1 fun t reply => .done (h.2.2 t reply)

/-- The library serves the writers of newTxSigHashes. -/
theorem writes (u : Usable p A) (small : most < 2 ^ 62) (enough : A.strict.charge most ≤ fee)
    (digest : A.strict.charge 32 ≤ fee) :
    RV64.SigHashes.Writers p (library A) A.strict depth most fee K m where
  output I start first ptr cap msg cost s _ _ e itab held _ b long wide fits room lined source clear
      text apart _ :=
    called ((collects u small enough digest).output I start first ptr cap msg s e itab held b long
      wide fits room lined source clear text apart)
  script I start first ptr cap msg input cost s _ _ e itab held _ b long fits size wide source
      clear actual room :=
    called ((annexes u small enough digest).varBytes I start first ptr cap msg input s e itab held b
      fits long size wide source clear actual room)
  amount I start first ptr cap msg cost s _ _ e itab held _ b _ _ _ type _ fits room _ _ _ :=
    called (by
      refine extends_ u ?_ b.held (by rw [argument_length]; exact fits) small enough room listed
        fun heap a g => ⟨⟨rfl, rfl, rfl⟩, rfl, a, g⟩
      unfold plan
      dsimp only
      rw [e.pc]
      iterate 21 rw [ite_eq_right (by decide)]
      rw [ite_eq_left rfl, ite_eq_left type])

/-- The library appends slices to buffers. -/
theorem sums (u : Usable p A) (small : most < 2 ^ 62) (enough : A.strict.charge most ≤ fee) :
    SumCalls p (library A) A.strict depth most fee where
  write I start ptr cap msg input s e b fits room _ _ _ _ actual := by
    refine extends_ u ?_ b fits small enough room listed fun heap a g =>
      ⟨⟨rfl, rfl, rfl⟩, rfl, a, g⟩
    unfold plan
    dsimp only
    rw [e.pc]
    iterate 20 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl, actual]

/-- The library serves newTxSigHashes, if the code and the constants are loaded. -/
theorem computes (u : Usable p A) (small : most < 2 ^ 61) (enough : A.strict.charge most ≤ fee)
    (digest : A.strict.charge 32 ≤ fee)
    (texts : ∀ t ∈ (RV64.SigHashes.body, btcdRV64NewTxSigHashesBody) :: RV64.SigHashes.texts,
      Linked p I m t)
    (constants : ∀ t ∈ hashesType :: RV64.SigHashes.constants, Constant p I m t)
    (compares : RV64.SigHashes.Compares p I m) :
    RV64.SigHashes.BodyTools p (library A) A.strict I m depth fee most where
  tools := {
    texts := fun t mem => texts t (.tail _ mem)
    constants := fun t mem => constants t (.tail _ mem)
    makes := fun I start s e type => makes u .buffer I start s e type
    writers := writes u (by omega) enough digest
    sums := sums u (by omega) enough
    sha := (sha u digest).toShaCalls
    short := small }
  code := texts _ (.head _)
  compares := compares
  type := constants _ (.head _)
  makes := hashed u

end BtcLean.Impl.ISA.RV64.Runtime
