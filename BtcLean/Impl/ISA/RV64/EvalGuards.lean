import BtcLean.Impl.ISA.RV64.EvalEntry
import Std.Tactic.BVDecide

/-!
  # The four C++ statics in the linked RV64 interpreter

  After initialization, the interpreter still calls the guard helper
  once per static. Each helper call executes linked bytes. The inactive
  initialization branches can then be excluded from the trace.

  Checked claims:
  * The four guard addresses and the helper share the loader bias.
  * The initialized path reaches the signature version test with the
    arguments and save area intact, without external transitions.
-/

namespace BtcLean.Impl.ISA.RV64.Eval
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {base sp : Word}
  {s : State} {link addr : Word}

private theorem low {a off : Word} (aligned : a.toNat % 2 = 0)
    (even : off &&& ~~~1 = off) : (a + off) &&& ~~~1 = a + off := by
  have bit : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [aligned]
  clear aligned
  bv_decide

/-- One live, readable initialization guard disjoint from the interpreter's stack. -/
def Initialized (p : Permissions) (m : Memory) (sp a : Word) : Prop :=
  DataAccess p.readable a 1 ∧ DisjointRead sp 1744 a 1 ∧ readLE m a 1 ≠ 0

/-- The guard helper starts with a valid link and the address of the next static guard. -/
def Call (base sp : Word) (r : Nat → Word) (m : Memory) (link addr : Word) (s : State) : Prop :=
  s.pc = (base + 0x20f40a) &&& ~~~1 ∧ s.regs 1 = base + link ∧
    s.regs 10 = base + addr ∧ Live r sp s.regs ∧ s.mem = m

/-- The guard returned zero with the interpreter state intact. -/
def Back (base sp : Word) (r : Nat → Word) (m : Memory) (link : Word) (s : State) : Prop :=
  s.pc = base + link ∧ s.regs 10 = 0 ∧ Live r sp s.regs ∧ s.mem = m

private theorem invoke {heap : Memory}
    (guard : Text.Mapped (base + 0x20f40a) coreRV64GuardAcquire m)
    (ex : TextAccess p (base + 0x20f40a) coreRV64GuardAcquire.size)
    (even : base.toNat % 2 = 0) (ra : link &&& ~~~1 = link)
    (init : Initialized p m sp (base + addr)) (frame : Framed m heap sp 1744)
    (args : Call base sp r heap link addr s)
    (apart : DisjointRead sp 1744 (base + 0x20f40a) coreRV64GuardAcquire.size) :
    CheckedArrives p s (Back base sp r heap link) := by
  obtain ⟨pc, saved, pointer, live, mem⟩ := args
  obtain ⟨valid, outside, set⟩ := init
  have mapped := frame.mapped apart guard
  rw [low even (by decide)] at pc
  have entry : (⟨base + 0x20f40a, s.regs, heap⟩ : State) = s := by rw [← pc, ← mem]
  have done := Guard.returns_initialized (r := s.regs) mapped ex
    (pointer.symm ▸ valid) (by rw [pointer, frame _ _ outside]; exact set)
    (by rw [saved]; exact low even ra)
  rw [entry] at done
  obtain ⟨before, t, path, _, ret, dest, zero, same, keep⟩ := done
  refine ⟨t, path.tail ret, dest.trans saved, zero, ?_, same⟩
  simpa (disch := decide) only [Live, keep] using live

local macro "following " incoming:ident mapped:ident back:ident taken:ident : tactic =>
  `(tactic|
    (obtain ⟨pc, regs, mem⟩ := $incoming
     obtain ⟨atPC, zero, live, same⟩ := $back
     dsimp only at atPC zero live same
     subst pc mem
     rv_block $mapped
     rw [zero, $taken (by decide)]
     rv_block $mapped
     refine ⟨_, .refl, rfl, rfl, rfl, ?_, rfl⟩
     simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live))

private theorem second (mapped : Text.Mapped base part m)
    (ex : TextAccess p base part.size) (back : Back base sp r m 102 s) :
    CheckedArrives p s (Call base sp r m 122 0x6c8188) := by
  following s mapped back ite_eq_right

private theorem third (mapped : Text.Mapped base part m)
    (ex : TextAccess p base part.size) (back : Back base sp r m 122 s) :
    CheckedArrives p s (Call base sp r m 142 0x6c8198) := by
  following s mapped back ite_eq_right

private theorem fourth (mapped : Text.Mapped base part m)
    (ex : TextAccess p base part.size) (back : Back base sp r m 142 s) :
    CheckedArrives p s (Call base sp r m 232 0x6c81a0) := by
  following s mapped back ite_eq_left

private theorem finish (mapped : Text.Mapped base part m)
    (ex : TextAccess p base part.size) (back : Back base sp r m 232 s) :
    CheckedArrives p s (Back base sp r m 236) := by
  obtain ⟨pc, regs, mem⟩ := s
  obtain ⟨atPC, zero, live, same⟩ := back
  dsimp only at atPC zero live same
  subst pc mem
  rv_block mapped
  rw [zero, ite_eq_right (by decide)]
  exact ⟨_, .refl, rfl, zero, live, rfl⟩

/-- The helper and its four arguments are the locations from the Core
symbol table, relative to the same loader bias as the interpreter. -/
theorem guard_locations (bias : Word) :
    let pc := bias + coreRV64EvalScriptBase
    pc + 0x20f40a = bias + coreRV64GuardAcquireBase ∧
    pc + 0x6c8178 = bias + coreRV64ZeroGuard ∧ pc + 0x6c8188 = bias + coreRV64OneGuard ∧
    pc + 0x6c8198 = bias + coreRV64FalseGuard ∧ pc + 0x6c81a0 = bias + coreRV64TrueGuard := by
  simp only [BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The complete interpreter and guard helper are present, and all four
static objects have already been initialized. -/
structure Warm (p : Permissions) (m : Memory) (base sp : Word) : Prop where
  /-- The loaded text is the linked interpreter. -/
  text : Text.Mapped base coreRV64EvalScript m
  /-- The interpreter may fetch from its image. -/
  exec : TextAccess p base coreRV64EvalScript.size
  /-- Its image is disjoint from the save area. -/
  safe : DisjointRead sp 1744 base coreRV64EvalScript.size
  /-- The actual acquisition helper is loaded at the relocated target. -/
  guard : Text.Mapped (base + 0x20f40a) coreRV64GuardAcquire m
  /-- The helper text can be fetched. -/
  guardEx : TextAccess p (base + 0x20f40a) coreRV64GuardAcquire.size
  /-- The helper text cannot be overwritten by interpreter spills. -/
  guardSafe : DisjointRead sp 1744 (base + 0x20f40a) coreRV64GuardAcquire.size
  /-- The zero object has been initialized. -/
  zero : Initialized p m sp (base + 0x6c8178)
  /-- The one object has been initialized. -/
  one : Initialized p m sp (base + 0x6c8188)
  /-- The false vector has been initialized. -/
  no : Initialized p m sp (base + 0x6c8198)
  /-- The true vector has been initialized. -/
  yes : Initialized p m sp (base + 0x6c81a0)

/-- The interpreter executes all four guard checks and reaches the
version test with its arguments and the caller's save area intact. -/
theorem initialized {guard canary : Word}
    (ready : Warm p m base sp)
    (write : Span p.writable sp 1744) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 1744)
    (cell : DataAccess p.readable (base + 0x6bba48#64) 8)
    (ptr : readLE m (base + 0x6bba48#64) 8 = guard)
    (cellSafe : DisjointRead sp 1744 (base + 0x6bba48#64) 8)
    (valid : DataAccess p.readable guard 8)
    (value : readLE m guard 8 = canary)
    (guardSafe : DisjointRead sp 1744 guard 8) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t.pc = base + 236 ∧ Live r sp t.regs ∧
      Framed m t.mem sp 1744 ∧ Saved t.mem sp canary r) := by
  have fits : 0 + 236 ≤ coreRV64EvalScript.size := by decide +kernel
  have image := region_mapped ready.text 0 236
  have fetch := region_span ready.exec.2 fits
  have safe := region_apart ready.safe fits
  rw [BitVec.add_zero] at image fetch safe
  have ex : TextAccess p base part.size := ⟨ready.exec.1, fetch⟩
  obtain ⟨s₁, path, pc, ret, arg, live, frame, saved⟩ :=
    start image safe write aligned stack cell ptr cellSafe valid value guardSafe ex
  have mapped := frame.mapped safe image
  have first : Call base sp r s₁.mem 102 0x6c8178 s₁ := ⟨pc, ret, arg, live, rfl⟩
  obtain ⟨a, run₁, zero⟩ := invoke ready.guard ready.guardEx ready.exec.1
    (by decide : (102 : Word) &&& ~~~1 = 102) ready.zero frame first ready.guardSafe
  obtain ⟨s₂, step₂, two⟩ := second mapped ex zero
  obtain ⟨b, run₂, one⟩ := invoke ready.guard ready.guardEx ready.exec.1
    (by decide : (122 : Word) &&& ~~~1 = 122) ready.one frame two ready.guardSafe
  obtain ⟨s₃, step₃, three⟩ := third mapped ex one
  obtain ⟨c, run₃, no⟩ := invoke ready.guard ready.guardEx ready.exec.1
    (by decide : (142 : Word) &&& ~~~1 = 142) ready.no frame three ready.guardSafe
  obtain ⟨s₄, step₄, four⟩ := fourth mapped ex no
  obtain ⟨d, run₄, yes⟩ := invoke ready.guard ready.guardEx ready.exec.1
    (by decide : (232 : Word) &&& ~~~1 = 232) ready.yes frame four ready.guardSafe
  obtain ⟨t, last, dest, _, kept, mem⟩ := finish mapped ex yes
  refine ⟨t, path.trans (run₁.trans (step₂.trans (run₂.trans (step₃.trans
    (run₃.trans (step₄.trans (run₄.trans last))))))), dest, kept, ?_⟩
  rw [mem]
  exact ⟨frame, saved⟩

end BtcLean.Impl.ISA.RV64.Eval
