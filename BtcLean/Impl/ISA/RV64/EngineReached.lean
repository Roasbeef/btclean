import BtcLean.Impl.ISA.RV64.EngineEnding
import BtcLean.Impl.ISA.RV64.EngineSource
import BtcLean.Impl.ISA.RV64.EngineTabled

/-!
  # The end of NewEngine for a witness program on RV64

  NewEngine has stored a witness program. It then looks for the spent output, if the caller
  gives a source, and returns the engine.

  Checked claims:
  * `Reached.returns`: without a source the constructor returns the engine.
  * `Reached.fetches`: with a source it returns the engine with the table of spent outputs.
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
  obtain ⟨before, t, tail, ret, last, ok⟩ := ready.finishProgram program E.cache none' E.setup
    E.free
    engine array E.fetch read write second.access.guard E.parser.guard E.parser.apart
    (by have := E.parser.room; omega) E.top E.link
  refine ⟨t, ?_⟩
  have data := (fields 0 0 0).same ok.2.2.2.2.2.2.2.2.2.bytes
  rcases run with rfl | ⟨src, k, few, answers⟩
  · exact ⟨before, before, _, via.append tail, weaker _ _ (.inl rfl), ret, last, ok, data⟩
  · exact ⟨mid, before, _, via, weaker _ _ (.inr ⟨src, k, few, answers.append tail⟩), ret, last,
      ok, data⟩

/-- With a source the constructor returns the engine with the table. The first fact names the
answers that lead to it. -/
theorem Reached.fetches
    (h : Reached hash g p live respond old vm pair main alt r m script len cap s)
    (E : Ending p live respond old m r)
    (F : Source p live respond old m r n rows row method out)
    (weaker : ∀ s t, Sourced p live respond old m r n row method out s t → rest s t) :
    ∃ q t, Built hash g (SourcedAt p live respond old m r n row method out q) p live respond old
        vm pair main alt r m script len cap t ∧
      Built hash g rest p live respond old vm pair main alt r m script len cap t ∧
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
  have answers : SourcedAt p live respond old m r n row method out q mid before :=
    ⟨vm, pair, main, alt, s, u, run, table, call⟩
  refine ⟨q, t, ⟨mid, before, _, via, answers, ret, last, ok, (fields q n n).same bytes⟩,
    ⟨mid, before, _, via, weaker _ _ ⟨q, answers⟩, ret, last, ok, (fields q n n).same bytes⟩,
    ?_, ⟨?_, ?_, ?_⟩, held⟩
  · exact ⟨⟨store.1.1, store.1.2.1, store.1.2.2.mono fun _ no mem =>
      no (.inl (.inl (.inl (.inl (.inl mem)))))⟩, store.2⟩
  all_goals
    simp (disch := decide) only [bytes.read, withOutputs, DisjointRead.read_field,
      Scan.read_eight]

end BtcLean.Impl.ISA.RV64.NewEngine
