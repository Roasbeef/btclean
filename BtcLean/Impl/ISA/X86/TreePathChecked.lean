import BtcLean.Impl.ISA.X86.TreePathScan

/-!
  # verifyWitnessProgram checks that a tapscript parses on x86-64

  A tapscript without an OP_SUCCESS opcode has to parse before btcd runs it.

  Checked claims:
  * If the script does not parse, every run returns an error.
  * If it parses, every run reaches the hash of the leaf, with the words of the
    frame that the rest of the function needs.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot (zeroAdd)
open BtcLean.Impl.ISA.X86.WitnessKeyPath (verify verifyArea InVerify)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g vm link data room len wit cap : Word}
  {depth d cost fee k : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {post : State → Prop} {l : Fields} {script : List UInt8}

/-- The function passes the script to checkScriptParses. -/
theorem parseEnter (user : Canonical p)
    (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (Runs (verify + 3386) sp g) l cost s)
    (at_ : (392, 8, vm) ∈ l) (a0 : (216, 8, data) ∈ l) (a1 : (144, 8, len) ∈ l)
    (a2 : (160, 8, room) ∈ l) (engine : Span (fun x => p.readable x ∧ I x) vm 440)
    (version : readLE start (vm + 80) 2 = 0) (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      Enters btcdAMD64CheckScriptParsesBase (verify + 3429) sp g s.mem u ∧ u.regs 0 = 0 ∧
        u.regs 3 = data ∧ u.regs 1 = len ∧ u.regs 7 = room := by
  have w : readLE s.mem (sp + 392) 8 = vm := h.know _ at_
  have w0 : readLE s.mem (sp + 216) 8 = data := h.know _ a0
  have w1 : readLE s.mem (sp + 144) 8 = len := h.know _ a1
  have w2 : readLE s.mem (sp + 160) 8 = room := h.know _ a2
  have number : readLE s.mem (vm + 80) 2 = 0 :=
    (h.locals.frame.read ((engine.field 80 2 (by decide)).mono fun _ h => h.2)).trans version
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  simp only [zeroAdd, run.stack, w, w0, w1, w2, number]
  refine ⟨h.get user (q := 392) (k := 8) (by decide),
    (user.read (engine.mono fun _ h => h.1)).field 80 2 (by decide),
    h.get user (q := 216) (k := 8) (by decide), h.get user (q := 144) (k := 8) (by decide),
    h.get user (q := 160) (k := 8) (by decide), Taproot.below user h.locals.frame deep,
    by dsimp only; decide, _, .refl, ?_⟩
  suffices at_ : Enters btcdAMD64CheckScriptParsesBase (verify + 3429) sp g s.mem _ from
    ⟨at_, rfl, rfl, rfl, rfl⟩
  exact enters% run

/-- An error of the parser is the result. -/
theorem malformed (user : Canonical p)
    (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (Runs (verify + 3429) sp g) l cost s)
    (bad : s.regs 0 ≠ 0) (at_ : (384, 8, link) ∈ l) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u => Leaves sp g link s u ∧ u.regs 0 = s.regs 0 ∧
      u.regs 3 = s.regs 3 := by
  have run := h.run
  have back : readLE s.mem (sp + 384) 8 = link := h.know _ at_
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  rw [ite_eq_left (by simpa using bad)]
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 376) (k := 8) (by decide), h.get user (q := 384) (k := 8) (by decide),
    (congrArg BitVec.toNat back).trans_lt canonical, ⟨back, rfl, run.thread, run.low, run.high⟩,
    rfl⟩

/-- Without an error the function goes on to the hash of the leaf. -/
theorem parsed (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (Runs (verify + 3429) sp g) l cost s)
    (fine : s.regs 0 = 0) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first (Runs (verify + 3438) sp g) l cost u ∧
        u.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  rw [ite_eq_right (by simpa using fine)]
  exact ⟨by dsimp only; decide, _, .refl, h.goto (run.next (by change _ + _ = _; decide)
    ⟨rfl, rfl, rfl, rfl⟩) rfl, rfl⟩

/-- The function checks that the script parses. -/
theorem checkedRuns
    (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram))
    (tools : LeafTools p lib H d fee I start)
    (h : InVerify p H sp g depth I start start (Runs (verify + 3386) sp g)
      (leafed data (word script.length) room k (entered link vm wit cap)) cost s)
    (deep : 360 + d ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (bytes : Span (fun x => p.readable x ∧ I x) data script.length)
    (contents : Stored data script start) (size : script.length < 2 ^ 31)
    (fits : script.length ≤ room.toNat) (small : room.toNat < 2 ^ 63)
    (read : Span (fun x => p.readable x ∧ I x) vm 440)
    (version : readLE start (vm + 80) 2 = 0) (rich : cost + fee ≤ H.room start)
    (refused : ∀ t, ¬Spend.Parses script → t.regs 0 ≠ 0 →
      Stopped p H sp g link depth I start (cost + fee) t → Served p lib post t)
    (agreed : ∀ t, Spend.Parses script →
      InVerify p H sp g depth I start start (Runs (verify + 3438) sp g)
        (leafed data (word script.length) room k (entered link vm wit cap)) (cost + fee) t →
      Served p lib post t) :
    Served p lib post s := by
  have user := tools.user
  refine .block (parseEnter (vm := vm) (data := data) (len := word script.length) (room := room)
    user code h (by simp) (by simp) (by simp) (by simp) read version (by omega))
    fun t ⟨at_, t0, t3, t1, t7⟩ => ?_
  have f := h.locals.frame
  have inner : 8 + (352 + d) ≤ depth := by omega
  have source : Source p H ⟨sp, depth, 424⟩ s.mem data script.length :=
    .input f (bytes.mono fun _ h => h.1) (bytes.mono fun _ h => h.2)
  have stored : Stored (t.regs 3) script t.mem := fun i lt => by
    rw [t3]
    exact ((at_.enter f tools.parser inner (slots := 24) (by decide) (by decide)).frame.same _
      (bytes.2 i lt).2).trans (contents i lt)
  have left := (at_.room f (by omega)).trans' (by
    have := h.locals.effect.grown.room
    omega : fee ≤ H.room s.mem)
  have caller {u : State} (back : Back t u) (effect : GoEffect p writerAssert H (t.regs 4)
      [(t.regs 4 + 8, 16)] fee t.mem u.mem) :
      InVerify p H sp g depth I start start (Runs (verify + 3429) sp g)
        (leafed data (word script.length) room k (entered link vm wit cap)) (cost + fee) u := by
    have effect' := at_.effect f (by omega) effect (qs := [(sp, 16)]) fun r mem => .inr
      ⟨_, .head _, by
        obtain rfl := List.mem_singleton.mp mem
        rw [at_.up]
        exact .refl _⟩
    exact h.answer (at_.back back) effect' leafed_avoid (by decide) (by decide)
  have fits' : script.length ≤ (t.regs 7).toNat ∧ (t.regs 7).toNat < 2 ^ 63 := by
    rw [t7]
    exact ⟨fits, small⟩
  by_cases good : Spend.Parses script
  · refine .block (PayToHash.parse_run (at_.enter f tools.parser inner (by decide) (by decide))
      tools.next tools.parser user tools.tables (by omega) t0 t1 size fits'
      (by rw [t3]; exact at_.source f inner (by decide) source) stored good)
      fun u ⟨back, nil, effect⟩ => ?_
    exact Served.block (parsed code (caller back (effect.weaken (Nat.zero_le _))) nil)
      fun v ⟨hv, _⟩ => agreed v good hv
  refine (PayToHash.parse_wrong tools.errors (at_.enter f tools.parser inner (by decide)
    (by decide)) tools.next tools.parser user tools.tables le_rfl t0 t1 size fits'
    (by rw [t3]; exact at_.source f inner (by decide) source) stored good tools.pay left).bind
    fun u ⟨back, bad, effect⟩ => ?_
  have hu := caller back effect
  refine Served.block (malformed user code hu bad (by simp) canonical)
    fun v ⟨⟨run, vm_⟩, v0, _⟩ => ?_
  refine refused v good (by rwa [v0]) ⟨run, ?_⟩
  rw [vm_]
  exact hu.locals.forget (List.forall_mem_nil _)

end BtcLean.Impl.ISA.X86.WitnessTree
