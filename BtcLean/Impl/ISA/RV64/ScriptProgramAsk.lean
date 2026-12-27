import BtcLean.Impl.ISA.RV64.LeafCommitRun
import BtcLean.Impl.ISA.RV64.ParseServed
import BtcLean.Impl.ISA.RV64.ProgramAsk
import BtcLean.Impl.ISA.RV64.ScriptProgramTools
import BtcLean.Impl.ISA.RV64.ScriptProgramVerify

/-!
  # verifyWitnessProgram accepts a witness script on RV64

  For a version-zero program of 32 bytes the function hashes the last item of
  the witness, compares the digest with the program and checks that the script
  parses. It then calls growslice for the script list of the engine.

  Checked claims:
  * If the program is the SHA-256 digest of the script, every run reaches the
    entry of growslice with the old list as argument.
  * The frame then holds the header of the script, and the engine is
    unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Execute (memEqualAny)
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner parseRun)
open BtcLean.Impl.ISA.RV64.Taproot (ReadyIn hopEqual same_argument)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify InVerify hopGrow stored_of)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {I : Word → Prop}
  {g S link vm wit cap prog pair q room : Word} {D e n : Nat}
  {s : State} {script : List UInt8}

/-- The state at the call to growslice. -/
structure AskingScript (p : Permissions) (H : GoHeap) (sp g : Word) (d : Nat) (I : Word → Prop)
    (vm wit count cap link pair q len room : Word) (m : Memory) (t : State) : Prop where
  /-- Execution is at the entry of growslice. -/
  pc : t.pc = btcdRV64GrowSliceBase
  /-- The return address. -/
  ret : t.regs 1 = verify + 728
  /-- The stack pointer. -/
  stack : t.regs 2 = sp
  /-- The goroutine. -/
  thread : t.regs 27 = g
  /-- The arguments ask for a list of three scripts. -/
  args : t.regs 10 = pair ∧ t.regs 11 = 3 ∧ t.regs 12 = 2 ∧ t.regs 13 = 1 ∧
    t.regs 14 = btcdRV64ByteSliceTypeBase
  /-- The frame. -/
  frame : GoFrame p H ⟨sp, d, 424⟩ g I t.mem t.mem
  /-- The engine and the inputs are unchanged. -/
  same : ∀ x, I x ∨ Inner vm 440 x → t.mem x = m x
  /-- No heap was spent. -/
  grown : H.Grown 0 m t.mem
  /-- The known words of the frame. -/
  holds : ∀ f ∈ taken link vm wit count cap q len room, readLE t.mem (sp + word f.1) 8 = f.2.2
  /-- The return address that the caller saved is unchanged. -/
  outer : readLE t.mem (sp + word 384) 8 = readLE m (sp + word 384) 8

/-- The function has compared the digest of the script with the program. -/
theorem hashRun (tools : ScriptTools p lib H (fun x => I x ∨ Inner vm 440 x) s.mem e)
    (pc : s.pc = verify)
    (f : GoFrame p H ⟨S, D, 40⟩ g (fun x => I x ∨ Inner vm 440 x) s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (inside : Span (fun x => I x ∨ Inner vm 440 x) vm 440)
    (deep : 712 ≤ D ∧ e + 384 ≤ D) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (engine : s.regs 10 = vm) (list : s.regs 11 = wit)
    (count : s.regs 12 = word (n + 1)) (few : n ≤ 1000) (more : s.regs 13 = cap)
    (program : readLE s.mem (vm + 392) 8 = prog ∧ readLE s.mem (vm + 400) 8 = 32)
    (some_ : prog ≠ 0) (version : readLE s.mem (vm + 384) 8 = 0)
    (input : Span (fun x => I x ∨ Inner vm 440 x) prog 32 ∧ Span p.readable prog 32)
    (row : Span (fun x => I x ∨ Inner vm 440 x) (wit + word (24 * n)) 24 ∧
      Span p.readable (wit + word (24 * n)) 24 ∧ (wit + word (24 * n)).toNat % 8 = 0)
    (header : readLE s.mem (wit + word (24 * n)) 8 = q ∧
      readLE s.mem (wit + word (24 * n) + 8) 8 = word script.length ∧
      readLE s.mem (wit + word (24 * n) + 16) 8 = room) (small : script.length ≤ 10000)
    (space : script.length ≤ room.toNat ∧ room.toNat < 2 ^ 63)
    (body : Span (fun x => I x ∨ Inner vm 440 x) q script.length ∧
      Span p.readable q script.length) (contents : Stored q script s.mem)
    (hash : ShaReply.argument s.mem prog 32 = Sha256.sha256 script)
    (next : ∀ t, InVerify p H (S - word 384) g (D - 384) (fun x => I x ∨ Inner vm 440 x) s.mem s.mem
      (verify + 612) (taken link vm wit (word (n + 1)) cap q (word script.length) room) 0 t →
      t.regs 10 = 1 → Served p lib post t) : Served p lib post s := by
  have base : GoLocals writerAssert p H ⟨S, D, 40⟩ g (fun x => I x ∨ Inner vm 440 x) s.mem s.mem
      [(8, 32)] [] 0 s.mem := ⟨f, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  have code := tools.base.code
  have number : (word script.length).toNat = script.length := by
    rw [word, BitVec.toNat_ofNat]
    omega
  refine .block (scriptEnter code base (by omega) pc stack thread ret engine list count few more
    read align inside program some_ version row header small) fun t ⟨ht, t1, t10, t11, t12⟩ => ?_
  refine ht.hop (hopHash tools.shaJump) fun u hu regs um => ?_
  have u1 := (regs 1 (by decide)).trans t1
  have u10 := (regs 10 (by decide)).trans t10
  have u11 := (regs 11 (by decide)).trans t11
  have u12 := (regs 12 (by decide)).trans t12
  have frame := hu.locals.frame
  obtain ⟨fee, sha⟩ := tools.calls
  refine (sha.single _ s.mem script u (hu.enter tools.sha u1 (by decide) (by omega) (by decide))
    (by omega) u11 (by rw [u12]; exact space.1) (by rw [u12]; exact space.2) (by
      rw [hu.stack, u10]
      exact (Source.input frame body.2 body.1).enter frame (by dsimp only; omega)
        (by dsimp only; decide)) (by
      rw [u10, u11, frame.argument (by rw [number]; exact body.1)]
      exact ShaReply.reads rfl (by omega) contents)).run fun v ⟨back, digest, effect⟩ => ?_
  have hv := hu.reply u1 back effect (of_decide_eq_true rfl) (by decide) (by decide)
  rw [hu.stack] at digest
  -- The function copies the digest twice.
  refine .block (digestFirst code hv) fun w ⟨hw, w8, w7, w6, wm⟩ => ?_
  refine .block (hw.moved (code.part 428 (by decide) (by decide) (by decide +kernel))
    ByteLoop.roundLocal w8 w7 w6 (.inr (by decide)) (by decide) (of_decide_eq_true rfl)
    (by decide) (by decide)) fun x ⟨hx, one, _⟩ => ?_
  refine .block (digestSecond code hx) fun y ⟨hy, y7, y10, y6, ym⟩ => ?_
  refine .block ((hy.forget fun q mem => List.mem_append_right _ mem).moved
    (code.part 512 (by decide) (by decide) (by decide +kernel))
    ByteLoop.roundLow y7 y10 y6 (.inl (by decide)) (by decide) (of_decide_eq_true rfl)
    (by decide) (by decide)) fun z ⟨hz, two, _⟩ => ?_
  have hz := hz.forget fun q mem => List.mem_append_right _ mem
  refine .block (digestCompare code hz (by simp) read align inside program)
    fun t ⟨ht, t1, t10, t11, t12, tm⟩ => ?_
  refine ht.hop (hopEqual tools.equalJump) fun u hu regs um => ?_
  have u1 := (regs 1 (by decide)).trans t1
  have frame := hu.locals.frame
  have flag := tools.vector.now frame
  have compared := (memEqualAny (m := u.mem) (r := u.regs) (tools.equal.now frame) tools.equal.1
    (n := 32) (by decide) (frame.held.high frame.held.read (off := 114) (n := 32)
      (by dsimp only; decide))
    input.2 (by simpa using tools.vector.1.2 0 (by decide))
    (by simpa using flag 0 (by decide)) ((regs 10 (by decide)).trans t10)
    ((regs 11 (by decide)).trans t11) ((regs 12 (by decide)).trans t12)
    (by rw [u1]; decide)).arrives
  refine .block (from_pc hu.pc compared) fun r ⟨rpc, r2, r27, rm, _, same⟩ => ?_
  refine next r (by simpa using hu.goto ⟨rpc.trans u1, r2.trans hu.stack, r27.trans hu.thread⟩ rm)
    ?_
  rw [same, same_argument (by decide), frame.argument (len := word 32) input.1, um, tm]
  exact (two.trans ((congrArg (ShaReply.argument · _ _) ym).trans
    (one.trans ((congrArg (ShaReply.argument · _ _) wm).trans digest)))).trans hash.symm

/-- Every run of verifyWitnessProgram for the hash of a script that parses
reaches the call to growslice. -/
theorem askScript (tools : ScriptTools p lib H I s.mem e) (pc : s.pc = verify)
    (f : GoFrame p H ⟨S, D, 40⟩ g I s.mem s.mem) (cached : writerAssert.Cached p H s.mem)
    (own : GoOwned p H ⟨S, D, 40⟩ I vm 440 s.mem) (align : vm.toNat % 8 = 0)
    (deep : 712 ≤ D ∧ e + 384 ≤ D) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (engine : s.regs 10 = vm) (list : s.regs 11 = wit)
    (count : s.regs 12 = word (n + 1)) (few : n ≤ 1000) (more : s.regs 13 = cap)
    (program : readLE s.mem (vm + 392) 8 = prog ∧ readLE s.mem (vm + 400) 8 = 32)
    (some_ : prog ≠ 0) (version : readLE s.mem (vm + 384) 8 = 0)
    (plain : readLE s.mem (vm + 80) 2 = 0)
    (input : Span I prog 32 ∧ Span p.readable prog 32)
    (row : Span I (wit + word (24 * n)) 24 ∧
      Span p.readable (wit + word (24 * n)) 24 ∧ (wit + word (24 * n)).toNat % 8 = 0)
    (header : readLE s.mem (wit + word (24 * n)) 8 = q ∧
      readLE s.mem (wit + word (24 * n) + 8) 8 = word script.length ∧
      readLE s.mem (wit + word (24 * n) + 16) 8 = room) (small : script.length ≤ 10000)
    (space : script.length ≤ room.toNat ∧ room.toNat < 2 ^ 63)
    (body : Span I q script.length ∧ Span p.readable q script.length)
    (contents : Stored q script s.mem) (valid : Spend.Parses script)
    (hash : ShaReply.argument s.mem prog 32 = Sha256.sha256 script)
    (scripts : readLE s.mem (vm + 128) 8 = pair ∧ readLE s.mem (vm + 136) 8 = 2 ∧
      readLE s.mem (vm + 144) 8 = 2)
    (next : ∀ t, AskingScript p H (S - word 384) g (D - 384) I vm wit (word (n + 1)) cap link pair q
      (word script.length) room s.mem t → Served p lib post t) : Served p lib post s := by
  have fJ := f.fix own
  have inside := ScriptHash.inner (I := I) (off := 0) (size := 440) own.read.1 (by decide)
  simp only [word, BitVec.add_zero] at inside
  have toolsJ : ScriptTools p lib H (fun x => I x ∨ Inner vm 440 x) s.mem e :=
    tools.carry (fun _ => .inl) fun _ _ => rfl
  have wide {b : Word} {k : Nat} (h : Span I b k) : Span (fun x => I x ∨ Inner vm 440 x) b k :=
    h.mono fun _ => .inl
  refine hashRun toolsJ pc fJ cached own.read align inside deep stack thread ret engine list count
    few more program some_ version ⟨wide input.1, input.2⟩ ⟨wide row.1, row.2⟩ header small space
    ⟨wide body.1, body.2⟩ contents hash fun t ht yes => ?_
  refine .block (scriptParse (q := q) (len := word script.length) (room := room) toolsJ.base.code ht
    yes (by simp) ⟨by simp, by simp, by simp⟩ own.read align inside plain) fun v
      ⟨hv, v1, v10, v11, v12, v13, _⟩ => ?_
  have fv := hv.locals.frame.rebase
  have sameV : ∀ x, I x ∨ Inner vm 440 x → v.mem x = s.mem x := hv.locals.frame.same
  have toolsV := toolsJ.base.carry (fun _ h => h) sameV
  obtain ⟨pcV, rv, mv⟩ := v
  obtain rfl : pcV = btcdRV64CheckScriptParsesBase := hv.pc
  refine .block (parseRun (bytes := script) fv (by dsimp only; omega)
    (by dsimp only; omega) toolsV.parser toolsV.next (toolsV.lookup body.2) toolsV.barrier v1
    (by decide) hv.stack hv.thread v10 v11 v12 v13 (wide body.1)
    (fun i hi => (sameV _ (.inl (body.1.2 i hi))).trans (contents i hi)) (by omega)
    space.1 space.2 valid) fun w done => ?_
  -- The request for a longer list.
  have holdsW : ∀ f ∈ taken link vm wit (word (n + 1)) cap q (word script.length) room,
      readLE w.mem (S - word 384 + word f.1) 8 = f.2.2 := by
    intro f mem
    have h := hv.locals.holds f mem
    simp only [taken, entered, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (done.slot _ (by dsimp only; decide) (by dsimp only; decide)).trans h
  have hw : InVerify p H (S - word 384) g (D - 384) (fun x => I x ∨ Inner vm 440 x) mv w.mem
      (verify + 688) (taken link vm wit (word (n + 1)) cap q (word script.length) room) 0 w := by
    refine ⟨done.pc, done.stack, done.thread, done.frame, .refl, fun f mem => ?_, hv.locals.inside,
      hv.locals.cached.same fun x mine => done.outer x (fv.held.records x mine)⟩
    have h := holdsW f mem
    simp only [taken, entered, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h
  have reads (off k : Nat) (fits : off + k ≤ 440) :
      readLE mv (vm + word off) k = readLE s.mem (vm + word off) k :=
    hv.locals.frame.read (inside.field off k fits)
  refine .block (scriptGrow toolsV.code hw (by simp) done.nil own.read align inside
    ⟨(reads 128 8 (by decide)).trans scripts.1, (reads 136 8 (by decide)).trans scripts.2.1,
      (reads 144 8 (by decide)).trans scripts.2.2⟩)
    fun x ⟨hx, xm, x1, x10, x11, x12, x13, x14⟩ => ?_
  refine hx.hop (hopGrow toolsV.pay.growJump) fun y hy regs ym => ?_
  have mem : y.mem = w.mem := ym.trans xm
  refine next y ⟨hy.pc, (regs 1 (by decide)).trans x1, hy.stack, hy.thread,
    ⟨(regs 10 (by decide)).trans x10, (regs 11 (by decide)).trans x11,
      (regs 12 (by decide)).trans x12, (regs 13 (by decide)).trans x13,
      (regs 14 (by decide)).trans x14⟩, ?_, fun x one => ?_, ?_, ?_, ?_⟩
  · exact hy.locals.frame.rebase.fewer (fun x => .inl) f.guard.2.2
  · rw [mem]
    exact (done.frame.same x one).trans (sameV x one)
  · rw [mem]
    simpa using hv.locals.effect.grown.trans done.grown
  · rw [mem]
    exact holdsW
  rw [mem]
  refine (done.slot 384 (by decide) (by dsimp only; decide)).trans
    (hv.locals.effect.read (n := 8) ?_ ?_)
  · have low := StackArea.below_nat (sp := S) (k := 384) (by
      have := f.held.deep
      dsimp only at this
      omega)
    have h := f.used.area.field 0 8 (by dsimp only; decide)
    rw [show S + BitVec.ofNat 64 0 = S - word 384 + word 384 by
      rw [BitVec.sub_add_cancel]; exact BitVec.add_zero _] at h
    exact h.mono fun x safe => safe.deeper (by dsimp only at low ⊢; omega)
  intro q one i hi
  simp only [WitnessKeyHash.verifyArea, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at one
  have wide := (hv.locals.frame.held.base hv.locals.frame.held.read).1
  dsimp only at wide
  rcases one with rfl | rfl <;> dsimp only <;>
    rw [word, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] <;> omega

end BtcLean.Impl.ISA.RV64.WitnessScriptHash
