import BtcLean.Impl.ISA.X86.EngineFetcher
import BtcLean.Impl.ISA.X86.Wide.Direction

/-!
  # The direction flag while NewEngine runs on x86-64

  The string instructions of the linked hash functions read the direction flag. The first model of
  the processor does not have this flag. Therefore each of its runs keeps it, and only the replies
  of the runtime could change it.

  Checked claims:
  * If the runtime keeps the flag, then it has its first value at each place where NewEngine
    returns an engine or computes the hashes of the transaction.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.X86.FetchPrevOut (ViaFetch ViaTable)

/-- Every reply has the direction flag of the call. -/
def Unturned (respond : State → Option State) : Prop :=
  ∀ s t, respond s = some t → t.regs 48 = s.regs 48

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State} {s t : State}
  {sp g fs link ptr vm pair main alt script len cap : Word} {r : Nat → Word} {f : Flags}
  {m : Memory} {hash : Bool} {w : Option ProgramWords}

/-- The program keeps the flag. -/
private theorem run_turned (run : CheckedTrace p s t) : t.regs 48 = s.regs 48 :=
  Wide.Trace.direction (.of run)

section

variable (turn : Unturned respond)
include turn

/-- One call of the runtime keeps the flag. -/
private theorem call_turned {a b : State} (one : CheckedTrace p s a) (reply : respond a = some b)
    (two : CheckedTrace p b t) : t.regs 48 = s.regs 48 :=
  (run_turned two).trans ((turn _ _ reply).trans (run_turned one))

/-- The four allocations keep the flag. -/
theorem ViaStacks.turned (h : ViaStacks p live respond sp fs vm pair main alt r f m s) :
    s.regs 48 = r 48 := by
  obtain ⟨u, v, ⟨w, ⟨_, _, a, -, b, -, -, -, c⟩, _, _, d, -, e, -, -, -, f⟩,
    ⟨_, _, a', -, b', -, -, -, c'⟩, _, _, d', -, e', -, -, -, f'⟩ := h
  exact (call_turned turn d' e' f').trans ((call_turned turn a' b' c').trans
    ((call_turned turn d e f).trans (call_turned turn a b c)))

/-- So does the test for a canonical push. -/
theorem Rest.turned (h : Rest p respond s t) : t.regs 48 = s.regs 48 := by
  rcases h with rfl | ⟨_, _, _, _, _, -, _, _, _, _, _, _, a, -, b, c, -, d, e, -, f, g⟩
  · rfl
  exact (run_turned g).trans ((turn _ _ f).trans ((run_turned e).trans ((turn _ _ d).trans
    (call_turned turn a b c))))

/-- A returned engine comes with the first value of the flag. -/
theorem Created.turned (h : Created hash p live respond sp fs vm pair main alt r f m script len cap
    t w) : t.regs 48 = r 48 := by
  rcases h with ⟨_, _, path, rest, -, last, -⟩ | ⟨_, _, _, _, _, _, _, -, _, _, _, _, path, rest,
    ⟨_, _, a, -, b, -, -, -, c⟩, ⟨_, _, d, -, e, -, -, f⟩, -, last, -⟩
  · exact (run_turned (.single last)).trans ((rest.turned turn).trans (path.turned turn))
  exact (run_turned (.single last)).trans ((call_turned turn d e f).trans
    ((call_turned turn a b c).trans ((rest.turned turn).trans (path.turned turn))))

end

end BtcLean.Impl.ISA.X86.NewEngine
