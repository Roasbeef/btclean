import BtcLean.Impl.ISA.RV64.VerifyReject
import BtcLean.Impl.ISA.RV64.VerifyStart
import BtcLean.Impl.ISA.Spend.Empty

/-!
  # RV64 VerifyScript on two empty scripts

  The pinned verifier calls its own interpreter twice. Both evaluations
  return true. The outer stack test then fails, so the verifier returns
  false and optionally reports SCRIPT_ERR_EVAL_FALSE. The only external
  transitions are four zero fills through the resolved memset import.

  Checked claims:
  * For any unlocking script the first two zero fills lead to the
    first EvalScript call with the original script object.
  * With an empty unlocking script, the saved P2SH flag and selected
    witness reach the locking script call unchanged.
  * The linked call retires its return with preserved caller registers
    and reads outside the reserved frames and optional error field.
  * This result agrees with scriptCheck at any represented input with
    empty scriptSig and spent scriptPubKey, irrespective of witness.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp guard canary fn : Word} {response : State → Option State}

/-- Both the initial call and the empty-script path use the loaded
verifier and a resolved memset stub. -/
def Loaded (p : Permissions) (m : Memory) (bias sp err fn : Word) : Prop :=
  Text.Mapped (bias + coreRV64VerifyScriptBase) coreRV64VerifyScript m ∧
  TextAccess p (bias + coreRV64VerifyScriptBase) coreRV64VerifyScript.size ∧
  Outside sp err (bias + coreRV64VerifyScriptBase) coreRV64VerifyScript.size ∧
  Import p m bias sp err fn

/-- The two stack regions are readable and writable and every call
starts with the required alignment. -/
def Frames (p : Permissions) (sp : Word) : Prop :=
  Span p.readable sp 720 ∧ Span p.writable sp 720 ∧ sp.toNat % 16 = 0 ∧
  Span p.readable (child sp) 1744 ∧ Span p.writable (child sp) 1744

/-- The linked verifier prefix and both stack regions are available
from the loaded images and call frame assumptions. -/
theorem Loaded.context {err : Word} (loaded : Loaded p m bias sp err fn)
    (frames : Frames p sp) : Context p m bias sp err fn := by
  obtain ⟨text, exec, safe, lib⟩ := loaded
  obtain ⟨read, write, aligned, rd, wr⟩ := frames
  have fits : 0 + 612 ≤ coreRV64VerifyScript.size := by decide +kernel
  have image := region_mapped text 0 612
  have fetch := region_span exec.2 fits
  have outside := safe.field 0 612 fits
  rw [BitVec.add_zero] at image fetch outside
  have apart : Outside sp err (bias + coreRV64VerifyScriptBase) part.size := by
    rw [part, region_size fits]
    exact outside
  exact ⟨image, ⟨exec.1, fetch⟩, apart, lib, read, write, aligned, rd, wr⟩

/-- The static empty witness has already been initialized. -/
def WitnessReady (p : Permissions) (m : Memory) (bias sp : Word) : Prop :=
  DataAccess p.readable (bias + coreRV64WitnessGuard) 1 ∧
  readLE m (bias + coreRV64WitnessGuard) 1 ≠ 0 ∧
  DisjointRead sp 720 (bias + coreRV64WitnessGuard) 1

/-- The loaded verifier reaches the first zero fill with both stacks
empty, the selected witness in s2 and its caller saves in place. -/
theorem readyForSig (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (witness : WitnessReady p m bias sp) (stack : r 2 = sp + 720) (off : r 13 &&& 32 = 0) :
    CheckedArrives p ⟨bias + coreRV64VerifyScriptBase, r, m⟩ (fun t =>
      Fill (bias + coreRV64VerifyScriptBase) sp guard r 168 217 t ∧
      t.regs 18 = selectedWitness (bias + coreRV64VerifyScriptBase) (r 12) ∧
      Saved t.mem sp canary r ∧ Preserved sp (r 15) m t.mem) := by
  have ctx := loaded.context frames
  obtain ⟨image, exec, safe, _⟩ := loaded
  obtain ⟨helper, address, _⟩ := locations bias
  have interpreter := (Eval.guard_locations bias).1
  have text := env.warm.guard
  have fetch := env.warm.guardEx
  rw [interpreter, ← helper] at text fetch
  have cell := env.ptr
  rw [← same_cell] at cell
  unfold WitnessReady at witness
  rw [← address] at witness
  obtain ⟨read, set, apart⟩ := witness
  have status := fun h => (env.status h).1
  have separate := fun h => (env.status h).2.1
  exact enter image exec safe.1 ctx.write ctx.words stack cell.1 cell.2.1 cell.2.2.1
    env.value.1 env.value.2.1 env.value.2.2.1 text fetch read set apart off status separate

/-- Before the first interpreter call, the verifier keeps the
selected witness pointer in s2 across both zero fills. -/
theorem reachSigWithWitness (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (witness : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (off : r 13 &&& 32 = 0) :
    ∃ s, Memset.Via p fn response [sp + 217, sp + 258]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 224 (r 10) 216 s ∧
      s.regs 18 = selectedWitness (bias + coreRV64VerifyScriptBase) (r 12) ∧
      Intact r sp canary m s.mem := by
  obtain ⟨u, path, request, chosen, saved, frame⟩ := readyForSig loaded frames env witness stack off
  obtain ⟨s, calls, args, ptr, _, written, headers, kept⟩ :=
    prepareSig ((loaded.context frames).after frame) runtime request saved
  exact ⟨s, Memset.Via.prepend path calls, args, ptr.trans chosen, frame.trans written,
    headers, kept⟩

/-- With SIGPUSHONLY off, the verifier calls the unlocking interpreter
with the original script object and empty stacks after exactly two
resolved zero fills. -/
theorem reachSig (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (witness : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (off : r 13 &&& 32 = 0) :
    ∃ s, Memset.Via p fn response [sp + 217, sp + 258]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 224 (r 10) 216 s ∧
      Intact r sp canary m s.mem := by
  obtain ⟨s, path, call, _, intact⟩ :=
    reachSigWithWitness loaded frames env runtime witness stack off
  exact ⟨s, path, call, intact⟩

/-- With an empty unlocking script the checked verifier reaches the
locking script interpreter entry with the selected witness, saved P2SH
bit and empty stacks. Only four resolved zero fills are external. -/
theorem reachPk (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (witness : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (off : r 13 &&& 32 = 0)
    (sig : EmptyScript p m sp (r 15) (r 10)) :
    ∃ t, Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ t ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 t ∧
      t.regs 18 = selectedWitness (bias + coreRV64VerifyScriptBase) (r 12) ∧
      readLE t.mem (sp + 8) 8 = r 13 &&& 1 ∧ Intact r sp canary m t.mem := by
  have ctx := loaded.context frames
  obtain ⟨u, path, request, chosen, saved, frame⟩ :=
    readyForSig loaded frames env witness stack off
  obtain ⟨v, first, w1, back⟩ := runSig (ctx.after frame) (env.after frame) runtime request
    saved (sig.after frame)
  have after := (ctx.after frame).after back.2.2.2.2.1
  obtain ⟨w, copy, fill, ptr, w2, bit, kept, stable⟩ :=
    thirdFill after.text ctx.safe.1 ctx.read ctx.write ctx.words back ctx.exec
  obtain ⟨t, second, args, w3, flag, effects, headers, intact⟩ :=
    preparePk ((ctx.after frame).after kept) runtime fill ptr stable
  exact ⟨t, Memset.Via.prepend path (first.append (Memset.Via.prepend copy second)), args,
    w3.trans (w2.trans (w1.trans chosen)), flag.trans bit, frame.trans (kept.trans effects),
    headers, intact⟩

/-- Both interpreter calls succeed. The outer verifier returns false
after exactly the four listed external calls, with either witness
pointer choice and either P2SH setting when SIGPUSHONLY is off. -/
theorem rejects_empty
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (witness : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (off : r 13 &&& 32 = 0)
    (sig : EmptyScript p m sp (r 15) (r 10)) (pk : EmptyScript p m sp (r 15) (r 11)) :
    ∃ s, Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      Returns p s (Rejected sp r m) := by
  have ctx := loaded.context frames
  have status := fun h => (env.status h).1
  have separate := fun h => (env.status h).2.1
  obtain ⟨u, path, request, _, saved, frame⟩ :=
    readyForSig loaded frames env witness stack off
  obtain ⟨s, run, pc, ok, ptr, live, changed, done⟩ :=
    both (ctx.after frame) (env.after frame) runtime request saved
      (sig.after frame) (pk.after frame)
  have total := frame.trans changed
  have back : Back (bias + coreRV64VerifyScriptBase) sp guard canary r m 328 s :=
    ⟨pc, ok, ptr, live, total, done⟩
  exact ⟨s, Memset.Via.prepend path run, finish (ctx.after total).text ctx.read
    ctx.words stack link back status separate env.value ctx.exec⟩

open BtcLean.Script in
/-- On a represented input with both scripts empty, the linked RV64
VerifyScript verdict agrees with scriptCheck for every witness and
consensus flag choice. No equality of Script verdicts is assumed. -/
theorem returns_empty {flags : BtcLean.Script.Flags} {coins : List Coin}
    {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sigEmpty : input.scriptSig.code.val = []) (pkEmpty : coin.output.scriptPubKey.code.val = [])
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (witness : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (off : r 13 &&& 32 = 0)
    (sig : EmptyScript p m sp (r 15) (r 10)) (pk : EmptyScript p m sp (r 15) (r 11)) :
    ∃ s, Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      Returns p s (fun t => Rejected sp r m t ∧
        (t.regs 10 != 0) = scriptCheck flags coins i tx) := by
  obtain ⟨s, run, before, t, rest, ret, step, rejected⟩ :=
    rejects_empty loaded frames env runtime witness stack link off sig pk
  refine ⟨s, run, before, t, rest, ret, step, rejected, ?_⟩
  rw [rejected.2.2.1, Spend.scriptCheck_empty flags ordered selected spent sigEmpty pkEmpty]
  rfl

end BtcLean.Impl.ISA.RV64.Verify
