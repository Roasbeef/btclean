import BtcLean.Impl.ISA.RV64.EvalPayloadSparePlace

/-!
  # An in-place RV64 EvalScript push

  At the return from GetScriptOp the caller holds a successful,
  nonempty push. With the minimal-data policy disabled and space
  left in the stack, only the new payload needs fresh storage.

  Checked claims:
  * The checked dispatch reaches the depth test with the exact new item.
  * The actual reader, cursor and older stack entries remain intact.
  * The limit accepts item 1000 and routes item 1001 to the error path.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias base fn sp stack array slot buf ptr stop a : Word} {m heap out : Memory}
  {s t u v : State} {r regs : Nat → Word} {d count n k cap : Nat} {bytes : List UInt8}

variable {op : UInt8} {token : Script.Token} {tail rest : List UInt8}

open Spare (Layout Held Result Via)

/-- The in-place push preserves the byte cursor from the token
reader, including any length prefix and the complete payload. -/
theorem Spare.Result.position (h : Result live r array buf ptr d count cap bytes m out)
    (cursor : readLE m (r 2 + 208) 8 = a + word token.byteSize) :
    readLE out (r 2 + 208) 8 = a + word token.byteSize :=
  (h.frame 208 8 (by decide)).trans cursor

/-- The active base-version dispatch checks the successful reader
length and opcode before selecting the data-push branch. -/
theorem Spare.Layout.dispatch
    (env : Layout p live m base r array buf d count cap token.data)
    (ok : r 10 = 1) (version : r 22 = 0) (active : r 24 = -1)
    (opcode : readLE m (r 2 + 204) 4 = word token.opcode.toNat)
    (parse : Script.Token.read op tail = some (token, rest))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520) :
    ∃ regs, CheckedTrace p ⟨base + 400, r, m⟩ ⟨base + 1146, regs, m⟩ ∧ Held r regs := by
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have image := region_mapped env.image 0 1408
  have fetch := region_span env.exec.2 fits
  rw [BitVec.add_zero] at image fetch
  have align : (r 2).toNat % 8 = 0 := by have := env.aligned; omega
  have endPtr := env.reader.1.2.1
  rw [BitVec.add_assoc] at endPtr
  have size : (readLE m (r 2 + 320) 8 - readLE m (r 2 + 312) 8).toNat ≤ 520 := by
    rw [show readLE m (r 2 + 320) 8 = buf + word token.data.length from endPtr,
      env.reader.1.1, BitVec.add_comm buf, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
    omega
  have low := push parse pos
  obtain ⟨⟨pc, regs, heap⟩, route, target, _, _, same, kept⟩ :=
    afterRead image env.access align ok version active size opcode (by omega) ⟨env.exec.1, fetch⟩
  dsimp only at target same kept
  rw [ite_eq_right (by omega)] at target
  subst pc heap
  refine ⟨regs, route, ?_⟩
  intro j hj
  apply kept
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
  omega

/-- A legal nonempty push into a stack with room reaches the
combined depth test after one allocation and the checked copy.
The prior stack, reader and caller frame survive the insertion. -/
theorem sparePush
    (env : Layout p live m (bias + coreRV64EvalScriptBase) r array buf d count cap token.data)
    (ok : r 10 = 1) (version : r 22 = 0) (active : r 24 = -1)
    (opcode : readLE m (r 2 + 204) 4 = word token.opcode.toNat)
    (parse : Script.Token.read op tail = some (token, rest))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (runtime : Spare.Runtime p (withBuffer live array (24 * count)) response
      (bias + coreRV64EvalScriptBase) (r 2) token.data.length
      ⟨bias + coreRV64EvalScriptBase + 400, r, m⟩)
    (lib : Spare.Library p live response bias fn array count token.data.length m) :
    let base := bias + coreRV64EvalScriptBase
    ∃ ptr t,
      Via p live response base fn (r 2) array buf ptr count token.data.length
        ⟨base + 400, r, m⟩ t ∧
      Heap.Fresh (withBuffer live array (24 * count)) p.readable p.writable
        0 0 ptr token.data.length ∧
      Spare.Ready base d r t.mem t ∧
      Result live r array buf ptr d count cap token.data m t.mem := by
  obtain ⟨regs, route, held⟩ := env.dispatch ok version active opcode parse pos bound
  obtain ⟨ptr, s, ask, fresh, pc, saved, point, size, dst, keep⟩ :=
    env.allocate pos bound route held runtime
  obtain ⟨u, transfer, ready, kept, slot, len, data, same, header, copied⟩ :=
    env.move lib pos bound pc saved point size dst keep fresh
  obtain ⟨t, trace, next, result⟩ :=
    env.place fresh ready kept slot len data same header copied
  exact ⟨ptr, t, ⟨s, u, ask, transfer, trace⟩, fresh, next, result⟩

/-- The checked depth comparison takes the overflow branch for
the 1001st item. At every lower depth it reaches the cursor test
with the active sentinel, registers and stack result intact. -/
theorem spareLimit (env : Layout p live m base r array buf d count cap bytes)
    (path : Via p live response base fn (r 2) array buf ptr count bytes.length
      ⟨base + 400, r, m⟩ t)
    (site : Spare.Ready base d r t.mem t)
    (result : Result live r array buf ptr d count cap bytes m t.mem) :
    ∃ u, CheckedTrace p t u ∧ u.pc = (if d = 1000 then base + 5608 else base + 508) ∧
      Held r u.regs ∧ u.regs 24 = -1 ∧ u.mem = t.mem ∧
      Result live r array buf ptr d count cap bytes m u.mem := by
  have image := path.mapped env.image env.exec env.code
  obtain ⟨u, trace, pc, held, active, same⟩ := site.check env.depth image env.exec
  exact ⟨u, trace, pc, held, active, same, same.symm ▸ result⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload
