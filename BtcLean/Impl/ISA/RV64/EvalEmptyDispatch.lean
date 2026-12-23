import BtcLean.Impl.ISA.RV64.StackCopyEmptyGrowth
import BtcLean.Impl.ISA.RV64.EvalPayloadFull

/-!
  # Dispatching an empty push onto a full RV64 stack

  A zero byte count satisfies the payload bound. The opcode test
  still uses the original byte, including an explicit length opcode.

  Checked claims:
  * The full-stack call passes the reader and insertion point.
  * The growth helper returns to the checked depth test.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Full

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (beforeMove bothArrays afterMove)
open Spare (Held Ready)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias base fn sp guard canary old array buf ptr a : Word} {m heap out : Memory}
  {s t u v : State} {r regs rs : Nat → Word} {d n k cap : Nat} {bytes : List UInt8}
  {op : UInt8} {token : Script.Token} {tail rest : List UInt8}

/-- An empty reader and a bounded push opcode select the linked
growth helper with the current end pointer as insertion point. -/
theorem Layout.dispatchNull (env : Layout p live m base guard canary r old buf d cap [])
    (ok : r 10 = 1) (version : r 22 = 0) (active : r 24 = -1)
    (opcode : readLE m (r 2 + 204) 4 = word op.toNat)
    (low : op.toNat ≤ 78) :
    ∃ regs, CheckedTrace p ⟨base + 400, r, m⟩ ⟨base + -0x4b752, regs, m⟩ ∧
      Called base r regs old d := by
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have image := region_mapped env.image 0 1408
  have fetch := region_span env.exec.2 fits
  rw [BitVec.add_zero] at image fetch
  have ex : TextAccess p base body.size := ⟨env.exec.1, fetch⟩
  have endPtr := env.reader.1.2.1
  rw [BitVec.add_assoc] at endPtr
  have size : (readLE m (r 2 + 320) 8 - readLE m (r 2 + 312) 8).toNat ≤ 520 := by
    rw [show readLE m (r 2 + 320) 8 = buf + word 0 from endPtr,
      env.reader.1.1, BitVec.add_comm buf, BitVec.add_sub_cancel]
    decide
  obtain ⟨⟨pc, mid, heap⟩, route, target, _, _, same, kept⟩ :=
    afterRead image env.access env.aligned ok version active size opcode (by omega) ex
  dsimp only at target same kept
  rw [ite_eq_right (by omega)] at target
  subst pc heap
  have top := kept 2 (by decide)
  have stack := kept 9 (by decide)
  obtain ⟨⟨pc, regs, heap⟩, invoke, here, link, dst, point, src, same, held⟩ :=
    callCopyFull (r := mid) (start := old) (finish := old + word (24 * d))
      image (top.symm ▸ env.access) (top.symm ▸ env.aligned)
      (by rw [stack]; exact env.growth.stackVec.2.1)
      (by rw [stack]; exact env.growth.stackVec.2.2.2.1)
      (by rw [stack]; exact env.growth.full.1)
      (top.symm ▸ env.refs) (top.symm ▸ env.off) ex
  dsimp only at here link dst point src same held
  subst pc heap
  rw [top] at src
  refine ⟨regs, route.trans invoke, link, dst.trans stack, point, src, ?_⟩
  intro j hj
  refine (held j ?_).trans (kept j ?_)
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
    omega

/-- The helper restores the live registers and the interpreter
computes the new depth using the relocated header. -/
theorem Layout.resumeNull (env : Layout p live m base guard canary r old buf d cap [])
    (site : Called base r regs old d)
    (calls : StackCopy.NullGrowth p live response (base + -0x4b752) (r 2 + -112)
      old array d ⟨base + -0x4b752, regs, m⟩ t)
    (grown : StackCopy.Grown live regs (r 2 + -112) old array 0 d m [] t) :
    ∃ u, CheckedTrace p t u ∧ Spare.Ready base d r u.mem u ∧
      Result live r old array buf 0 d cap [] m u.mem := by
  have result := env.result site grown
  have image := calls.mapped env.image env.exec env.code
  obtain ⟨pc, rs, heap⟩ := t
  obtain ⟨link, ⟨_, sp, gp, tp, _, stack, obj, err, _, st, ver, index, _, _, _, stop⟩, _⟩ :=
    grown
  dsimp only at link sp gp tp stack obj err st ver index stop
  rw [site.1] at link
  subst pc
  have held : Held r rs := by
    intro j hj
    refine Eq.trans ?_ (site.2.2.2.2 j hj)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> assumption
  obtain ⟨inverse, read⟩ := env.inverse result.kept
  obtain ⟨u, trace, ready⟩ := countAfter image env.exec env.access env.aligned
    env.growth.stackVec.2.1 env.growth.stackVec.2.2.2.1 inverse read result.stack
    ((result.frame 336 8 (by decide)).trans env.alt)
    ((result.frame 344 8 (by decide)).trans env.last) env.growth.depth.2 held
  have same : u.mem = heap := ready.2.2.2.2.2.2.2
  exact ⟨u, trace, same.symm ▸ ready, same.symm ▸ result⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Full
