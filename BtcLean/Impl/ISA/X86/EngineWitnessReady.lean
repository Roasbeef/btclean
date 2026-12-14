import BtcLean.Impl.ISA.X86.EngineWitnessCall

/-!
  # The x86-64 constructor reaches its witness helper

  Both stack allocations have the same layout with WITNESS enabled.
  The second allocation returns to the code that installs the alternate
  stack, checks the flags and passes the selected input to the helper.

  Checked claims:
  * A typed alternate stack response and checked continuation reach
    buildWitnessProgram with the constructor frame still live.
  * The ordinary engine model keeps its P2SH marker clear through both
    stack installations and the helper call.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (assigned stackStores roots withObject)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap model : Memory} {r : Nat → Word}
  {sp vm pair fs main alt : Word} {s : State} {i count len n : Nat}
  {respond : State → Option State}

/-- With both required flag bits set, the alternate stack response
reaches the helper with the supplied engine model, saved caller state,
both script headers and the selected witness presence byte. -/
theorem AtAltWith.toBuild (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count len)
    (h : AtAltWith model p live sp fs vm pair m r e.script (word len) e.cap main s)
    (fields : e.WitnessFields live n)
    (enabled : ∀ a, (readLE (stackStores model vm 320 a 1000) vm 4).getLsbD 12 = true ∧
      (readLE (stackStores model vm 320 a 1000) vm 4).getLsbD 0 = true)
    (runtime : StackRuntime p (withObject (roots live vm pair) main (24 * 1003))
      respond s sp (r 14) fs (btcdAMD64NewEngineBase + 1531) 1000) :
    ∃ alt t, ViaStack p (withObject (roots live vm pair) main (24 * 1003)) respond sp (r 14) fs
        (btcdAMD64NewEngineBase + 1531) 1000 alt s t ∧
      WitnessCall sp fs vm r e.script (word len) e.cap n t ∧
      FrameData p live sp vm pair m r e.script (word len) e.cap
        (stackStores model vm 320 alt 1000) t.mem := by
  obtain ⟨alt, ⟨pc, regs, flags, out, tls⟩, path, addr, top, bp, thread, seg, lo, hi,
    ptr, _, _, data⟩ := h.toWitness env runtime
  dsimp only at addr top bp thread seg lo hi ptr data
  subst pc tls
  obtain ⟨on, hash⟩ := enabled alt
  obtain ⟨_, t, run, call, same⟩ :=
    callWitness (f := flags) (fs := fs) env e fields data top bp thread lo hi ptr on hash
  exact ⟨alt, t, ViaStack.append path run, call, by rw [same]; exact data.push _⟩

/-- An unmarked engine retains its zero P2SH byte after the header
and stack stores, independently of the script lengths. -/
theorem stacksModel_marker (vm pair len : Word) (r : Nat → Word) (main alt : Word) :
    readLE (stacksModel vm pair len r main alt) (vm + 82) 1 = 0 := by
  unfold stacksModel mainModel stackStores scriptsModel assigned fields
  split <;> simp (disch := decide) only [Btcd.RiscV.DisjointRead.read_field] <;>
    rw [Btcd.RiscV.readByte] <;> rfl

/-- On the unmarked path the helper receives the original locking
script and the selected input. No engine field is assumed at the
helper boundary. -/
theorem AtAlt.toBuild (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count len)
    (h : AtAlt p live sp fs vm pair m r e.script (word len) e.cap main s)
    (fields : e.WitnessFields live n)
    (on : (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = true)
    (hash : (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = true)
    (runtime : StackRuntime p (withObject (roots live vm pair) main (24 * 1003))
      respond s sp (r 14) fs (btcdAMD64NewEngineBase + 1531) 1000) :
    ∃ alt t, ViaStack p (withObject (roots live vm pair) main (24 * 1003)) respond sp (r 14) fs
        (btcdAMD64NewEngineBase + 1531) 1000 alt s t ∧
      WitnessCall sp fs vm r e.script (word len) e.cap n t ∧
      FrameData p live sp vm pair m r e.script (word len) e.cap
        (stacksModel vm pair (word len) r main alt) t.mem ∧
      readLE t.mem (vm + 82) 1 = 0 := by
  have enabled (a : Word) :
      (readLE (stacksModel vm pair (word len) r main a) vm 4).getLsbD 12 = true ∧
      (readLE (stacksModel vm pair (word len) r main a) vm 4).getLsbD 0 = true := by
    rw [stacksModel_flags]
    exact ⟨on, hash⟩
  obtain ⟨alt, t, path, call, data⟩ := AtAltWith.toBuild env e h fields enabled runtime
  exact ⟨alt, t, path, call, data, (data.bytes.read 82 1 (by decide)).trans (stacksModel_marker ..)⟩

end BtcLean.Impl.ISA.X86.NewEngine
