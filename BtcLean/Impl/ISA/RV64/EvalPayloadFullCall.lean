import BtcLean.Impl.ISA.RV64.EvalPayloadFullLayout

/-!
  # Calling the RV64 full-stack helper after a successful read

  The interpreter compares the payload length with 520, tests the
  opcode and dispatches the data push. The equal end and limit
  pointers select the linked insertion helper.

  Checked claims:
  * A nonempty data push reaches the actual insertion call.
  * The insertion point is the end of all previous stack elements.
  * An arbitrary unread suffix and all caller memory are unchanged.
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

/-- A nonempty data push with no spare slot passes the interpreter's
size and opcode tests and reaches the linked growth helper, with the
caller's current depth and the source address from the reader. -/
theorem Layout.dispatch (env : Layout p live m base guard canary r old buf d cap token.data)
    (ok : r 10 = 1) (version : r 22 = 0) (active : r 24 = -1)
    (opcode : readLE m (r 2 + 204) 4 = word token.opcode.toNat)
    (parse : Script.Token.read op tail = some (token, rest))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520) :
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
    rw [show readLE m (r 2 + 320) 8 = buf + word token.data.length from endPtr,
      env.reader.1.1, BitVec.add_comm buf, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
    omega
  have low := push parse pos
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

end BtcLean.Impl.ISA.RV64.Eval.Payload.Full
