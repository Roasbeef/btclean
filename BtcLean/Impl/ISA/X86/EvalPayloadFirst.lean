import BtcLean.Impl.ISA.X86.EvalPayloadRead

/-!
  # The first nonempty data token in x86-64 EvalScript

  The entry supplies script bytes in either prevector layout.
  Initialization sets the cursor and empty data vector before
  the first reader call.

  Checked claims:
  * Reads of interpreter slots outside the three outputs survive.
  * The first call returns the represented bytes and cursor with
    unchanged depth, activity, base version and push policy.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open GetOp (newPC deletePC UserPermit)
open Numeric (LiveExit)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base sp low fs err ret data stop canary buf a : Word}
  {op : UInt8} {tail rest : List UInt8} {token : Script.Token} {n k : Nat}
  {s t u : State} {response : State → Option State}

/-- The reader preserves each live caller field outside its outputs. -/
theorem Kept.slot (keep : Kept live low sp heap out)
    (reserved : LiveExit live base sp (r 7) err) (top : sp = low + 136)
    (off : Word) (j : Nat) (hi : off.toNat + j ≤ 1856)
    (gap : off.toNat + j ≤ 180 ∨ 192 ≤ off.toNat)
    (header : off.toNat + j ≤ 288 ∨ 312 ≤ off.toNat) :
    readLE out (sp + off) j = readLE heap (sp + off) j := by
  apply keep
  · simpa [word] using reserved.frame.field off.toNat j hi
  · simpa [word] using (above top).field off.toNat j hi
  all_goals
    apply DisjointRead.atOffsets
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    norm_num
    omega

/-- The full caller state at the return to EvalScript includes the
original exit frame, with all changes concentrated in the reader's
outputs and the two nested stack areas. -/
def FirstRead (p : Permissions) (live : Word → Prop) (r : Nat → Word) (m : Memory)
    (base sp low fs ret err data stop buf : Word) (token : Script.Token) (t : State) : Prop :=
  ∃ heap, Read p live base sp low fs (r 6) data buf token heap t ∧
    Framed (pending err (r 9) m) heap sp 1848 ∧ ExitFrame p heap base sp fs ret err r ∧
    (readLE t.mem (sp + 96#64) 4).truncate 32 = 0 ∧
    (readLE t.mem (sp + 112#64) 4).truncate 32 = -1 ∧
    (readLE t.mem (sp + 68#64) 4).truncate 32 = (r 2).truncate 32 &&& 64 ∧
    readLE t.mem (sp + 144#64) 8 = stop ∧ readLE t.mem (sp + 160#64) 8 = r 7 ∧
    (readLE t.mem (sp + 168#64) 4).truncate 32 = 0 ∧ References t.mem sp

/-- Both loop counters are zero when the first reader returns. -/
def Counters (sp : Word) (m : Memory) : Prop :=
  (readLE m (sp + 100#64) 4).truncate 32 = 0 ∧
  (readLE m (sp + 108#64) 4).truncate 32 = 0

/-- The linked interpreter calls GetScriptOp and returns with the
fresh push data before advancing either of its two counters. The saved
checker, execution data, script start and flag word are still in place. -/
theorem firstWithInputs (prog : Program p m base sp fs err canary ret r data stop (op :: tail))
    (env : Inputs p live m r base sp low fs err canary data (op :: tail).length)
    (small : (op :: tail).length ≤ 10000)
    (parse : Script.Token.read op tail = some (token, rest))
    (pos : 0 < token.data.length)
    (runtime : Runtime p live response base sp low ⟨base, r, f, m, fs⟩) :
    ∃ buf t, Allocated p live response base sp low buf token.data.length ⟨base, r, f, m, fs⟩ t ∧
      Counters sp t.mem ∧ InputSlots t.mem sp data (r 1) r ∧
      FirstRead p live r m base sp low fs ret err data stop buf token t := by
  obtain ⟨_, ⟨pc, rs, flags, mem, seg⟩, init, first, count, index, saved, frame, inputs⟩ :=
    firstIterationCounters (f := f) prog.ready prog.access prog.write prog.aligned prog.stack
      prog.version prog.arg prog.slot prog.caller prog.outputs prog.size prog.ptr prog.storage
      prog.object.1
      small (by rw [← prog.view.distance, BitVec.add_comm, BitVec.sub_add_cancel]) prog.view.live
      true
  obtain ⟨atLoop, thread, activeRegs, refs, depth, active, minimal, cursor, last, slot, stack, ver,
    yes, empty, alt, endAlt⟩ := first
  dsimp only at atLoop thread activeRegs refs depth active minimal cursor last slot stack ver yes
  dsimp only at empty alt endAlt count index saved frame inputs
  subst pc seg
  obtain ⟨top, bp, script⟩ := activeRegs
  have view := prog.view.after (scriptAfter frame prog.script.1 prog.script.2)
  have layout := storageAfter frame prog.object.1 prog.object.2 prog.storage
  have image := preserve init prog.ready.text prog.ready.exec
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped image 0 2048
  have fetch := region_span prog.ready.exec fits
  rw [BitVec.add_zero, ← body_eq] at code fetch
  have h := prog.reader
  have reader : Reader p mem base sp fs data (op :: tail).length :=
    ⟨preserve init h.code h.exec, h.exec, h.safe, h.script, h.byte, h.read, h.write, h.key⟩
  obtain ⟨_, safe, key, _, _, link, _⟩ := prog.caller
  have child := env.after init ((frame _ _ safe).trans (pending_read m key))
  have bound : token.data.length < 2 ^ 31 := by
    have eq := congrArg List.length (Script.Token.read_consumes parse).2.1
    rw [List.length_append, List.length_drop] at eq
    simp only [List.length_cons] at small
    omega
  obtain ⟨buf, t, run, state⟩ :=
    read (f := flags) code prog.access prog.write top bp refs
      (by rw [script]; exact layout.endAt view) (by rw [script]; exact prog.size)
      (by rw [script]; exact prog.ptr) fetch reader view cursor prog.script.1 safe parse pos
      bound empty child (fun call path => runtime call (init.reaches.trans path))
  rw [script] at state
  have same := state.2.2.2.1.slot env.reserved env.copy.depth
  have exit : ExitFrame p mem base sp fs ret err r :=
    ⟨image, prog.ready.exec, prog.access, prog.write, prog.stack, saved, safe, prog.outputs.2.2,
      fun nz => ⟨key.2.2 nz, link.2.2 nz⟩, slot, yes, empty.1, alt, endAlt⟩
  refine ⟨buf, t, Numeric.ViaNew.prepend run init, ?_, ?_, mem, state, frame, exit, ?_, ?_, ?_,
    (same _ _ (by decide) (by decide) (by decide)).trans last,
    (same _ _ (by decide) (by decide) (by decide)).trans stack, ?_, ?_⟩
  · simp (disch := decide) only [Counters, same, count, index, and_self]
  · simp (disch := decide) only [InputSlots, same]
    exact inputs
  · rw [same _ _ (by decide) (by decide) (by decide), depth]
  · rw [same _ _ (by decide) (by decide) (by decide), active]
  · rw [same _ _ (by decide) (by decide) (by decide), minimal]
  · rw [same _ _ (by decide) (by decide) (by decide), ver]
  simp (disch := decide) only [References, same]
  exact refs

/-- The first read leaves both loop counters at zero. -/
theorem firstWithCounters
    (prog : Program p m base sp fs err canary ret r data stop (op :: tail))
    (env : Inputs p live m r base sp low fs err canary data (op :: tail).length)
    (small : (op :: tail).length ≤ 10000)
    (parse : Script.Token.read op tail = some (token, rest))
    (pos : 0 < token.data.length)
    (runtime : Runtime p live response base sp low ⟨base, r, f, m, fs⟩) :
    ∃ buf t, Allocated p live response base sp low buf token.data.length ⟨base, r, f, m, fs⟩ t ∧
      Counters sp t.mem ∧ FirstRead p live r m base sp low fs ret err data stop buf token t := by
  obtain ⟨buf, t, path, counters, _, state⟩ := firstWithInputs prog env small parse pos runtime
  exact ⟨buf, t, path, counters, state⟩

/-- From the linked entry, every nonempty push in the base size
limit returns through GetScriptOp with its exact fresh buffer. -/
theorem first (prog : Program p m base sp fs err canary ret r data stop (op :: tail))
    (env : Inputs p live m r base sp low fs err canary data (op :: tail).length)
    (small : (op :: tail).length ≤ 10000)
    (parse : Script.Token.read op tail = some (token, rest))
    (pos : 0 < token.data.length)
    (runtime : Runtime p live response base sp low ⟨base, r, f, m, fs⟩) :
    ∃ buf t, Allocated p live response base sp low buf token.data.length ⟨base, r, f, m, fs⟩ t ∧
      FirstRead p live r m base sp low fs ret err data stop buf token t := by
  obtain ⟨buf, t, path, _, state⟩ := firstWithCounters prog env small parse pos runtime
  exact ⟨buf, t, path, state⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
