import BtcLean.Impl.ISA.RV64.TreePathScan

/-!
  # verifyWitnessProgram checks that a tapscript parses on RV64

  A tapscript without an OP_SUCCESS opcode has to parse before btcd runs it.

  Checked claims:
  * If the script does not parse, every run returns an error.
  * If it parses, every run reaches the hash of the leaf, with the words of the
    frame that the rest of the function needs.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Taproot (ReadyIn)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify verifyArea InVerify)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g vm link data room len : Word}
  {depth cost fee : Nat} {I : Word → Prop} {start first m : Memory} {s t : State}
  {post : State → Prop} {l : Fields} {script : List UInt8}

/-- The function passes the script to checkScriptParses. -/
theorem parseEnter (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + 2520) l cost s) (at_ : (392, 8, vm) ∈ l)
    (a0 : (224, 8, data) ∈ l) (a1 : (152, 8, len) ∈ l) (a2 : (168, 8, room) ∈ l)
    (engine : Span (fun x => p.readable x ∧ I x) vm 440) (align : vm.toNat % 8 = 0)
    (version : readLE start (vm + 80) 2 = 0) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first btcdRV64CheckScriptParsesBase l cost u ∧
        u.mem = s.mem ∧ u.regs 1 = verify + 2536 ∧ u.regs 10 = 0 ∧ u.regs 11 = data ∧
        u.regs 12 = len ∧ u.regs 13 = room := by
  have w : readLE s.mem (sp + 392) 8 = vm := h.know _ at_
  have w0 : readLE s.mem (sp + 224) 8 = data := h.know _ a0
  have w1 : readLE s.mem (sp + 152) 8 = len := h.know _ a1
  have w2 : readLE s.mem (sp + 168) 8 = room := h.know _ a2
  have number : readLE s.mem (vm + 80) 2 = 0 :=
    (h.locals.frame.read ((engine.field 80 2 (by decide)).mono fun _ h => h.2)).trans version
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack, w, w0, w1, w2, number]
  exact ⟨h.get (q := word 392) (of_decide_eq_true rfl),
    ⟨by rw [BitVec.toNat_add, show BitVec.toNat (80 : Word) = 80 from rfl]; omega,
      (engine.mono fun _ h => h.1).field 80 2 (by decide)⟩,
    h.get (q := word 224) (of_decide_eq_true rfl), h.get (q := word 152) (of_decide_eq_true rfl),
    h.get (q := word 168) (of_decide_eq_true rfl), _, .refl,
    h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, rfl, by change _ + _ = _; decide, rfl,
    rfl, rfl, rfl⟩

/-- An error of the parser is the result. -/
theorem malformed (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + 2536) l cost s) (bad : s.regs 10 ≠ 0)
    (at_ : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => Leaves sp g link s u ∧ u.regs 10 = s.regs 10 ∧
      u.regs 11 = s.regs 11 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, cell⟩ := h.linkGet at_ (by decide)
  rv_window text ex
  rw [ite_eq_left (by simpa using bad)]
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨get, ⟨even, rfl, h.thread, rfl⟩, trivial⟩

/-- Without an error the function goes on to the hash of the leaf. -/
theorem parsed (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + 2536) l cost s) (fine : s.regs 10 = 0) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first (verify + 2540) l cost u ∧ u.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rw [ite_eq_right (by simpa using fine)]
  exact ⟨_, .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, rfl⟩

/-- The function checks that the script parses. -/
theorem checkedRuns {wit cap : Word} {k : Nat}
    (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (leaf : LeafCode p lib H g I start fee) (steady : SteadyCache p lib H)
    (h : InVerify p H sp g depth I start s.mem (verify + 2520)
      (leafed data (word script.length) room k (entered link vm wit cap)) 0 s)
    (rest : Rests p H sp g depth I start cost s.mem) (deep : 328 ≤ depth)
    (even : link &&& ~~~1 = link)
    (bytes : Span (fun x => p.readable x ∧ I x) data script.length)
    (contents : ∀ i (hi : i < script.length), start (data + word i) = script[i].toBitVec)
    (size : script.length < 2 ^ 31) (fits : script.length ≤ room.toNat)
    (small : room.toNat < 2 ^ 63)
    (read : Span (fun x => p.readable x ∧ I x) vm 440) (align : vm.toNat % 8 = 0)
    (version : readLE start (vm + 80) 2 = 0) (rich : cost + fee ≤ H.room start)
    (refused : ∀ t, ¬Spend.Parses script → t.pc = link → t.regs 2 = sp + 384 → t.regs 27 = g →
      t.regs 10 ≠ 0 → Rests p H sp g depth I start (cost + fee) t.mem → Served p lib post t)
    (agreed : ∀ t, Spend.Parses script → Rests p H sp g depth I start (cost + fee) t.mem →
      InVerify p H sp g depth I start t.mem (verify + 2540) (leafed data (word script.length)
        room k (entered link vm wit cap)) 0 t → Served p lib post t) :
    Served p lib post s := by
  refine .block (parseEnter (vm := vm) (data := data) (len := word script.length) (room := room)
    code h (by simp) (by simp) (by simp) (by simp) read align version)
    fun t ⟨ht, mem, t1, t10, t11, t12, t13⟩ => ?_
  have ft := ht.locals.frame.rebase
  have parts := leaf.code I t.mem vm vm (fun _ => id) fun x mem => ht.locals.frame.same x mem
  have tables := parts.tables (data := data) (bytes := script) bytes
  have run := ScriptHash.parsesRun (G := ⟨p, H, g, I, t.mem, vm, vm, 1003⟩) (lib := lib)
    (post := fun u => u.pc = verify + 2536 ∧ u.regs 2 = sp ∧ u.regs 27 = g ∧
      (u.regs 10 = 0 ↔ Spend.Parses script) ∧
      GoSpent H sp [(sp + word 8, 16)] fee t.mem u.mem) (r := t.regs)
    parts.parse ft deep (show 296 ≤ 424 by decide) tables t1 (by decide) ht.stack ht.thread t10 t11
    t12 t13
    (bytes.mono fun _ h => h.2) (fun i hi => (ht.locals.frame.same _ (bytes.2 i hi).2).trans
      (contents i hi)) size fits small leaf.pay (by
        have := rest.grown.room
        change fee ≤ H.room t.mem
        rw [mem]
        omega) fun u a b c d e => .done ⟨a, b, c, d, e⟩
  have start_ : t = ⟨btcdRV64CheckScriptParsesBase, t.regs, t.mem⟩ := by
    rw [← ht.pc]
  rw [start_]
  refine (steady.served run ht.locals.cached).bind
    fun u ⟨⟨u1, u2, u27, verdict, spent⟩, cached⟩ => ?_
  have rest2 := Rests.spent (by rwa [mem] : Rests p H sp g depth I start cost t.mem) spent cached
  have hu := afterScan ht u1 u2 u27 spent rest2
  by_cases ok : u.regs 10 = 0
  · refine RV64.Served.block (parsed code hu ok) fun v ⟨hv, vm_⟩ => ?_
    refine agreed v (verdict.mp ok) (by rwa [vm_]) ?_
    rwa [vm_]
  refine RV64.Served.block (malformed code hu ok (by simp) even)
    fun v ⟨⟨v1, v2, v27, vm_⟩, v10, _⟩ => ?_
  exact refused v (fun yes => ok (verdict.mpr yes)) v1 v2 v27 (by rwa [v10]) (by rwa [vm_])

end BtcLean.Impl.ISA.RV64.WitnessTree
