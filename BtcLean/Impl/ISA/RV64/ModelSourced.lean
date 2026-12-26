import BtcLean.Impl.ISA.RV64.EngineSource
import BtcLean.Impl.ISA.RV64.ModelFetcher
import BtcLean.Impl.ISA.RV64.ModelSetup

/-!
  # The runtime of the example with a source of spent outputs on RV64

  A caller of NewEngine that gives a source lets the runtime answer two more requests: one for
  the table of spent outputs, and the call of the method that finds an output. These follow the
  push of a redeem script, if there is one.

  Checked claims:
  * The runtime answers these requests at every point where NewEngine makes them.
  * The table is the next object after those of the push. Then at most 6081 words and the
    table are in use.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime (fetchBase)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {c : Scene} {flags : Script.Flags} {amount link : Word} {vm pair main alt q : Word}
  {s t : State}

/-- The answers of the runtime for a caller that gives the source of the example: the requests
for the push of a redeem script, or these and the two for the spent output. -/
def sourcing (c : Scene) (flags : Script.Flags) (amount link : Word) (s t : State) : Prop :=
  Rest permissions respond root (fetching c flags amount link) s t ∨
    Sourced permissions live respond root c.start (fetching c flags amount link)
      (word c.body.inputs.val.length) 0x4000 fetchBase Scene.record s t

/-- The number of inputs. -/
theorem input_count (l : c.Fits) : c.body.inputs.val.length ≤ 2 ^ 15 ∧
    (word c.body.inputs.val.length).toNat = c.body.inputs.val.length := by
  have few := l.bounds.inputs
  rw [word, BitVec.toNat_ofNat]
  omega

/-- The runtime and the fetcher of the example are a source of spent outputs. -/
theorem source_given (l : c.Fits) :
    NewEngine.Source permissions live respond root c.start (fetching c flags amount link)
      (word c.body.inputs.val.length) 0x1000000 0x4000 fetchBase Scene.record where
  look := lookup_input l
  tables _ _ _ _ _ _ via rest := by
    obtain ⟨few, size⟩ := input_count l
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, used, -⟩ := rest_place (start_used l) via rest
    refine table_runtime rfl (by omega) fun x mine => ?_
    obtain ⟨place, free⟩ := busy_lookup x mine
    exact ⟨by omega, free⟩
  outputs _ _ _ _ _ _ _ _ _ _ _ := fetch_runtime

/-- The five objects when NewEngine has the answers to all its requests. The runtime has given
away `k` words before the table. -/
theorem sourced_place (l : c.Fits)
    (via : ViaStacks permissions live respond root vm pair main alt (fetching c flags amount link)
      c.start s)
    (rest : SourcedAt permissions live respond root c.start (fetching c flags amount link)
      (word c.body.inputs.val.length) 0x4000 fetchBase Scene.record q s t) :
    (vm = spot 0 ∧ pair = spot 55 ∧ main = spot 61 ∧ alt = spot 3070) ∧
      ∃ k, 6070 ≤ k ∧ k ≤ 6081 ∧ q = spot k ∧
        arena.used t.mem = k + c.body.inputs.val.length ∧ arena.Valid t.mem := by
  obtain ⟨few, size⟩ := input_count l
  obtain ⟨_, _, _, _, u, v, first, table, fetched⟩ := rest
  obtain ⟨place, used, -⟩ := rest_place (start_used l) via first
  obtain ⟨rfl, next, valid⟩ := table_place table rfl (by omega)
  obtain ⟨last, valid⟩ := fetch_place fetched next valid
  exact ⟨place, _, used.1, used.2, rfl, by rw [last, size], valid⟩

end BtcLean.Impl.ISA.RV64.Model
