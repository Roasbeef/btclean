import BtcLean.Impl.ISA.Spend.CandidateParse
import BtcLean.Impl.ISA.X86.EnginePushParsed
import BtcLean.Impl.ISA.X86.EngineScriptInput

/-!
  # The x86-64 constructor reaches its parser loop for any two scripts

  Checked claims:
  * If the output script has not the P2SH form, or the rule for P2SH is off, then NewEngine makes
    two allocations and starts the loop.
  * It also does this for a P2SH output and an input script with pushes only.
  * Both scripts can be too long, and their pushes can be incomplete.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State} {m : Memory}
  {r : Nat → Word} {f : Flags} {sp fs script len cap : Word} {i count : Nat} {sig pk : List UInt8}

/-- NewEngine has made two allocations, and its loop starts at the input script. -/
def Starts (p : Permissions) (live : Word → Prop) (respond : State → Option State) (sp fs : Word)
    (r : Nat → Word) (f : Flags) (m : Memory) (script len cap : Word) : Prop :=
  ∃ vm pair s, ViaPair p live respond sp fs vm pair r f m s ∧
    AtLoopWith (fun _ => True) p live sp fs vm pair m r script len cap s

/-- The guard of the stack leaves room for the frame of NewEngine. -/
theorem ParserImage.enough (image : ParserImage p live m sp (r 14)) (env : Setup p live sp m)
    (access : Parse.CompleteAccess p (child sp) (r 14) script sig) :
    (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat := by
  have low := access.layout.read.1
  have high := env.read.1
  have guard := image.room
  have eq := congrArg BitVec.toNat (child_top sp)
  rw [BitVec.toNat_add] at eq ⊢
  change ((child sp).toNat + 232) % 2 ^ 64 = sp.toNat at eq
  change _ < (sp.toNat + 136) % 2 ^ 64
  omega

/-- Without the P2SH rule or the P2SH form, the loop starts after two allocations. -/
theorem starts_unlessHash (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count sig.length)
    (nonempty : word sig.length ≠ 0 ∨ r 3 ≠ 0)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false)
    (skip : (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = false ∨
      Script.isPayToScriptHash pk = false)
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (runtime : Objects p live respond sp fs r f m) (image : ParserImage p live m sp (r 14))
    (first : ScriptInput p live m sp (r 14) e.script e.cap sig)
    (second : ScriptInput p live m sp (r 14) (r 0) (r 1) pk) (size : r 3 = word pk.length) :
    Starts p live respond sp fs r f m e.script (word sig.length) e.cap := by
  obtain ⟨vm, t, path, ready⟩ := requestScriptsUnlessHash env e nonempty clean push
    (second.outsideHash size skip) stack lo hi first.access.guard (image.enough env first.access)
    runtime.1
  obtain ⟨pair, u, run, loop⟩ := ready.toLoop env (runtime.2 vm t path)
  exact ⟨vm, pair, u, ⟨t, path, run⟩, loop.pc, loop.top, loop.base, loop.thread, loop.segment,
    loop.low, loop.high, loop.cursor, loop.index, loop.engine, loop.array, trivial, loop.unlocking,
    loop.locking, loop.pairSlot, loop.vmSlot, loop.saved, loop.kept⟩

/-- For a P2SH output and an input script with pushes only, the loop starts after two
allocations. -/
theorem starts_hash (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count sig.length)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false)
    (active : (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = true)
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (runtime : Objects p live respond sp fs r f m)
    (engine : ∀ vm t, ViaObject p live respond sp (r 14) fs (btcdAMD64NewEngineBase + 261)
      btcdAMD64EngineTypeBase btcdAMD64EngineType 440 vm ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ t →
      ClearAt true sp vm 440)
    (free : StackClearAt true live sp) (image : ParserImage p live m sp (r 14))
    (scanner : PushImage p live m sp)
    (first : ScriptInput p live m sp (r 14) e.script e.cap sig)
    (second : ScriptInput p live m sp (r 14) (r 0) (r 1) pk) (size : r 3 = word pk.length)
    (lock : Script.isPayToScriptHash pk = true) (valid : Script.isPushOnly sig = true) :
    Starts p live respond sp fs r f m e.script (word sig.length) e.cap := by
  have complete : Spend.Parses sig := by
    by_contra bad
    rw [Spend.notPushOnly_of_malformed bad] at valid
    cases valid
  obtain ⟨vm, t, path, marked⟩ :=
    requestScriptsHash env e clean push active stack lo hi runtime.1
      (fun ptr u call => by simpa using (engine ptr u call).clear.2.1.storeField 0 248 (by decide))
      free image scanner (first.parsed complete) (second.parsed (Spend.parses_of_scriptHash lock))
      size lock first.small valid
  obtain ⟨pair, u, rest, loop⟩ := marked.toLoop env (runtime.2 vm t path)
  refine ⟨vm, pair, u, ⟨t, path, rest⟩, ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, -, last⟩ := loop
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, trivial, last⟩

end BtcLean.Impl.ISA.X86.NewEngine
