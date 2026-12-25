import BtcLean.Impl.ISA.RV64.EngineFetched
import BtcLean.Impl.ISA.RV64.EngineRefusal

/-!
  # The source of spent outputs of btcd's NewEngine on RV64

  For a spend with a witness program NewEngine looks for the spent outputs. The caller gives
  no source, or it gives an object with a method that finds an output. In the second case the
  runtime allocates a table, and NewEngine calls the method once.

  Checked claims:
  * `Reached.returns`: without a source NewEngine returns the engine and a nil error.
  * `Reached.fetches`: with a source it also does so. Then the engine has the table, and the
    table has the answer of the source.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.FetchPrevOut (GivesTable GivesOutput ViaTable ViaFetch)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {m : Memory} {r : Nat → Word} {g : Fin 4 → Word}
  {old vm pair main alt script len cap n rows row method out q : Word} {hash : Bool} {s t : State}
  {pk : List UInt8}

/-- The caller gives a source of spent outputs. The transaction has `n` inputs, and `row` is
the record of the signed one. The method `method` answers with the output at `out`. These are
answers after the four allocations, and after the requests for the push of a redeem script. -/
structure Source (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (old : Word) (m : Memory) (r : Nat → Word) (n rows row method out : Word) : Prop where
  /-- The data that the lookup reads. -/
  look : LookupInput p live old m r n rows row method
  /-- The runtime allocates the table. -/
  tables : ∀ vm pair main alt s t, ViaStacks p live respond old vm pair main alt r m s →
    Rest p respond old r s t →
      GivesTable p (duringLookup live old vm pair main alt) respond t (lookup old) (r 27) n
  /-- The method returns the output. -/
  outputs : ∀ vm pair main alt s t q u, ViaStacks p live respond old vm pair main alt r m s →
    Rest p respond old r s t →
    ViaTable p (duringLookup live old vm pair main alt) respond (lookup old) (r 27) n q t u →
    GivesOutput p (withObject (duringLookup live old vm pair main alt) q (8 * n.toNat)) respond m u
      (lookup old) (r 27) method (r 18) row out

/-- After the four allocations the runtime has answered the requests of `Rest`, then the
request for a table and the call of the method. -/
def Sourced (p : Permissions) (live : Word → Prop) (respond : State → Option State) (old : Word)
    (m : Memory) (r : Nat → Word) (n row method out : Word) (s t : State) : Prop :=
  ∃ vm pair main alt q u v, Rest p respond old r s u ∧
    ViaTable p (duringLookup live old vm pair main alt) respond (lookup old) (r 27) n q u v ∧
    ViaFetch p (withObject (duringLookup live old vm pair main alt) q (8 * n.toNat)) respond m
      (lookup old) (r 27) method (r 18) row out v t

/-- The engine at `vm` has the table `q` with `n` entries. The table is a new object, and its
entry for the signed input is `out`. -/
structure Tabled (p : Permissions) (live : Word → Prop) (old : Word) (r : Nat → Word)
    (n out vm q : Word) (m : Memory) : Prop where
  /-- The table is a new object. -/
  fresh : Allocated p live (lookup old) q (8 * n.toNat)
  /-- The engine has the slice of the table. -/
  slice : readLE m (vm + 104) 8 = q ∧ readLE m (vm + 112) 8 = n ∧ readLE m (vm + 120) 8 = n
  /-- The entry of the signed input. -/
  entry : readLE m (cell r q) 8 = out

/-- NewEngine has stored a witness program in the engine and is ready to look for the spent
output. -/
def Reached (hash : Bool) (g : Fin 4 → Word) (p : Permissions) (live : Word → Prop)
    (respond : State → Option State) (old vm pair main alt : Word) (r : Nat → Word) (m : Memory)
    (script len cap : Word) (t : State) : Prop :=
  ∃ mid model, ViaStacks p live respond old vm pair main alt r m mid ∧ Rest p respond old r mid t ∧
    ReadyWith model p live old vm pair m r script len cap main alt t ∧
    (t.regs 10 = r 13 ∧ t.regs 11 = r 14) ∧ readLE model (vm + 392) 8 ≠ 0 ∧
    ∀ q size spare,
      Fields m r vm pair script len cap main alt hash g (withOutputs model vm q size spare)

/-- What the end of the constructor needs. -/
structure Ending (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (old : Word) (m : Memory) (r : Nat → Word) : Prop where
  /-- The code of the constructor, and the frame. -/
  setup : Setup p live old m
  /-- The live bytes lie outside all frames. -/
  free : StackClear live old
  /-- So do the engine and the pair. -/
  apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
    Clear old vm 440 ∧ Clear old pair 48
  /-- The function that looks for the spent output. -/
  fetch : Loaded live old m btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut
    (TextAccess p btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size)
  /-- The tokenizer. -/
  parser : ParserImage p live m old (r 27)
  /-- The locking script. -/
  locking : ∃ pk, ParseInput p live m old (r 27) (r 10) (r 12) pk
  /-- The stack pointer. -/
  top : r 2 = old + 200
  /-- The return address. -/
  link : r 1 &&& ~~~1 = r 1
  /-- The cached hashes. -/
  cache : r 17 ≠ 0
  /-- The header of the transaction. -/
  source : Transaction p live old (r 13)
  /-- The type of the stack slots. -/
  stack : StackSetup p live old m

/-- Without a source the constructor returns the engine. -/
theorem Reached.returns
    (h : Reached hash g p live respond old vm pair main alt r m script len cap s)
    (E : Ending p live respond old m r) (none' : r 9 = 0)
    (weaker : ∀ s t, Rest p respond old r s t → rest s t) :
    ∃ t, Built hash g rest p live respond old vm pair main alt r m script len cap t := by
  obtain ⟨mid, model, via, run, ready, -, program, fields⟩ := h
  obtain ⟨_, _, objects, -, -⟩ := id via
  obtain ⟨engine, array⟩ := E.apart vm pair _ objects
  obtain ⟨pk, second⟩ := E.locking
  obtain ⟨read, write, low⟩ := lookup_spans second E.setup
  obtain ⟨before, t, tail, ret, last, ok⟩ := ready.finishProgram program E.cache none' E.setup E.free
    engine array E.fetch read write second.access.guard E.parser.guard E.parser.apart
    (by have := E.parser.room; omega) E.top E.link
  refine ⟨t, ?_⟩
  have data := (fields 0 0 0).same ok.2.2.2.2.2.2.2.2.2.bytes
  rcases run with rfl | ⟨src, k, few, answers⟩
  · exact ⟨before, before, _, via.append tail, weaker _ _ (.inl rfl), ret, last, ok, data⟩
  · exact ⟨mid, before, _, via, weaker _ _ (.inr ⟨src, k, few, answers.append tail⟩), ret, last,
      ok, data⟩

/-- With a source the constructor returns the engine with the table. -/
theorem Reached.fetches
    (h : Reached hash g p live respond old vm pair main alt r m script len cap s)
    (E : Ending p live respond old m r)
    (F : Source p live respond old m r n rows row method out)
    (weaker : ∀ s t, Sourced p live respond old m r n row method out s t → rest s t) :
    ∃ q t, Built hash g rest p live respond old vm pair main alt r m script len cap t ∧
      Tabled p live old r n out vm q t.mem := by
  obtain ⟨mid, model, via, run, ready, args, program, fields⟩ := h
  obtain ⟨_, _, objects, -, -⟩ := id via
  obtain ⟨engine, array⟩ := E.apart vm pair _ objects
  obtain ⟨pk, second⟩ := E.locking
  obtain ⟨read, write, low⟩ := lookup_spans second E.setup
  obtain ⟨q, u, table, before, t, call, ret, last, ok, held⟩ := ready.finishLookup args F.look
    program E.cache E.setup E.stack E.source E.free engine array E.fetch read write
    second.access.guard E.parser.guard E.parser.apart (by have := E.parser.room; omega) E.top E.link
    (F.tables _ _ _ _ _ _ via run) fun q u one => F.outputs _ _ _ _ _ _ q u via run one
  have bytes := ok.2.2.2.2.2.2.2.2.2.bytes
  have store : Allocated p (duringLookup live old vm pair main alt) (lookup old) q
      (8 * n.toNat) := by
    obtain ⟨-, -, -, -, -, -, -, store, -⟩ := id table
    exact store
  refine ⟨q, t, ⟨mid, before, _, via, weaker _ _ ⟨vm, pair, main, alt, q, s, u, run, table, call⟩,
    ret, last, ok, (fields q n n).same bytes⟩, ?_, ⟨?_, ?_, ?_⟩, held⟩
  · exact ⟨⟨store.1.1, store.1.2.1, store.1.2.2.mono fun _ no mem =>
      no (.inl (.inl (.inl (.inl (.inl mem)))))⟩, store.2⟩
  all_goals
    simp (disch := decide) only [bytes.read, withOutputs, DisjointRead.read_field,
      Scan.read_eight]

end BtcLean.Impl.ISA.RV64.NewEngine
