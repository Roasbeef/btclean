import BtcLean.Impl.ISA.RV64.EvalPayloadAppendPath
import BtcLean.Impl.ISA.RV64.EvalPayloadResume

/-!
  # RV64 inputs for copying into a full interpreter stack

  The first insertion can overwrite the outer stack object.
  The maximum and reciprocal for the second insertion must
  survive that write. The checked growth path also needs the
  truncated reciprocal and the reader's sized delete entry.

  Checked claims:
  * The interpreter and the stack helper use the same sized delete.
  * At the second call the full array, insertion position, guard,
    size constants and executable images meet the growth contract.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap : Memory} {s t u v : State} {cap n k : Nat}
  {token item : Script.Token} {op next : UInt8} {tail rest suffix bytes : List UInt8}

/-- Initial data needed for an insertion into a full stack beyond
the data already needed for the first insertion. -/
structure AppendTables (p : Permissions) (live : Word → Prop) (m : Memory)
    (base sp : Word) (r : Nat → Word) : Prop where
  /-- The first publication leaves the maximum element count intact. -/
  maximum : DisjointRead (r 10) 24 (base + -0x4b752 + 0x2f9a5a#64) coreRV64VectorMax.size
  /-- The truncated reciprocal is mapped outside the helper's frame. -/
  overflow : Heap.Image live (sp + -112) 112 m
    (base + -0x4b752 + 0x2f6bd2#64) coreRV64VectorOverflow
  /-- The helper can load the truncated reciprocal as an eight-byte word. -/
  access : DataAccess p.readable (base + -0x4b752 + 0x2f6bd2#64) 8
  /-- Initialization, interpreter spills and the status slot miss the word. -/
  safe : Numeric.SeparateData r sp (base + -0x4b752 + 0x2f6bd2#64) coreRV64VectorOverflow.size
  /-- The first publication also misses this word. -/
  away : DisjointRead (r 10) 24 (base + -0x4b752 + 0x2f6bd2#64) coreRV64VectorOverflow.size

/-- The stack helper receives a full singleton and an exact end
iterator, with all growth constants, code and caller data still present. -/
theorem appendInputs
    (copy : Eval.Copy.Inputs p live m r base sp guard canary)
    (env : Inputs p live m base sp guard data k)
    (maximum : Span live (base + -0x4b752 + 0x2f9a5a#64) coreRV64VectorMax.size)
    (tables : AppendTables p live m base sp r)
    (del : GetOp.deletePC (base + 0xa50a) = base + 0x20e1ae)
    (path : ReachedAppend p live response base fn sp buf fresh ptr dest n item.data.length
      ⟨base, r, m⟩ t)
    (state : ReadBack p live base sp guard canary cursor stop dest fresh ptr cap
      r bytes (next :: rest) m t)
    (steps : CheckedTrace p t u)
    (site : NextCopy base sp stop cursor dest fresh cap r item t.mem u)
    (old : Heap.Fresh (appending live ptr dest n cap) p.readable p.writable 0 0 fresh 24) :
    StackCopy.GrowthInputs p (appending live ptr dest n cap) u.mem u.regs
      (base + -0x4b752) (sp + -112) guard canary fresh 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, full, _, kept, check, _⟩ := state
  obtain ⟨_, link, top, dst, point, src, _, _, _, _, _, _, same⟩ := site
  rw [← same] at full kept check
  obtain ⟨_, cell, _, _, _, value, _⟩ := check
  have release := env.release
  rw [del, show base + 0x20e1ae = base + -0x4b752 + 0x259900 by
    rw [BitVec.add_assoc]; rfl] at release
  have b := copy.copy
  have factor : Span live (base + -0x4b752 + 0x2f6bca#64) coreRV64InverseThree.size := by
    rw [BitVec.add_assoc]
    exact copy.factor
  have gap : DisjointRead (r 10) 24 (base + -0x4b752 + 0x2f6bca#64)
      coreRV64InverseThree.size := by
    rw [BitVec.add_assoc]
    exact copy.reserved.factor
  refine ⟨⟨appendPrior _ _ _ _ b.code.span, b.code.apart,
      path.mapped steps b.code.mapped b.exec b.code.span⟩,
    ⟨appendPrior _ _ _ _ b.alloc.span, b.alloc.apart,
      path.mapped steps b.alloc.mapped b.entry b.alloc.span⟩,
    ⟨appendPrior _ _ _ _ release.1, writableApart b.write release.2.2.2,
      path.mapped steps release.2.1 release.2.2 release.1⟩,
    b.exec, b.entry, release.2.2, ⟨top.1.trans b.stack, ?_, b.aligned⟩,
    ⟨appendPrior _ _ _ _ b.frame, b.read, b.write⟩,
    ⟨b.cell.1, ?_, b.cell.2.2⟩, ?_,
    ⟨kept.mapped factor b.inv.2.2 copy.inv gap b.inv.1, b.inv.2⟩,
    ⟨kept.mapped maximum b.maximum.2.2 copy.maximum tables.maximum b.maximum.1, b.maximum.2⟩,
    ⟨⟨appendPrior _ _ _ _ tables.overflow.span, tables.overflow.apart,
      kept.mapped tables.overflow.span tables.overflow.apart tables.safe tables.away
        tables.overflow.mapped⟩, tables.access⟩,
    ?_, ?_, ⟨?_, point⟩, old, by decide⟩
  · rw [link]
    exact b.link
  · rw [BitVec.add_assoc]
    exact cell
  · rw [dst]
    exact ⟨appendPrior _ _ _ _ b.key.1, b.key.2.1, value, b.key.2.2.2⟩
  · rw [dst]
    exact ⟨appendPrior _ _ _ _ b.stackVec.1, b.stackVec.2⟩
  · rw [dst, src]
    exact ⟨appendPrior _ _ _ _ b.source.1, b.source.2⟩
  · rw [dst]
    exact full

end BtcLean.Impl.ISA.RV64.Eval.Payload
