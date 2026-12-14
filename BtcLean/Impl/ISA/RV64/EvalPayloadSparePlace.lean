import BtcLean.Impl.ISA.RV64.EvalPayloadSpareResult

/-!
  # Publishing a copied item in the RV64 interpreter

  After an in-place copy, the old end of the main stack still
  names the new slot. The interpreter reloads that end, advances it
  by 24, and computes the new depth from the same base pointer.

  Checked claims:
  * The caller's actual memory supplies every read in the publication.
  * The checked path reaches the depth comparison with the new item.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Spare

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias base fn sp stack array slot buf ptr stop a : Word} {m heap out : Memory}
  {s t u v : State} {r regs : Nat → Word} {d count n k cap : Nat} {bytes : List UInt8}

/-- The allocation and optional bulk copy are surrounded by
checked instructions, with no array replacement or release. -/
def Via (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp array buf ptr : Word) (count n : Nat) (s t : State) : Prop :=
  let allLive := withBuffer live array (24 * count)
  ∃ allocated copied,
    Numeric.ViaNew p allLive response (base + 0x20f6be) (base + 1214) sp (word n) ptr
      s allocated ∧
    ViaCopy p allLive response base fn sp buf ptr n allocated copied ∧
    CheckedTrace p copied t

/-- The checked path and both calls keep all live executable bytes intact. -/
theorem Via.mapped {code : Array (BitVec 8)}
    (path : Via p live response base fn sp array buf ptr count n s t)
    (image : Text.Mapped a code s.mem) (ex : TextAccess p a code.size)
    (span : Span live a code.size) : Text.Mapped a code t.mem := by
  obtain ⟨_, _, start, transfer, tail⟩ := path
  exact tail.mapped (transfer.mapped (start.mapped image ex (prior span)) ex (prior span)) ex.2

/-- The final stack and element stores publish the two actual
finish pointers. The checked continuation reads the reciprocal
and the empty alternate stack before testing the combined depth. -/
theorem Layout.place (env : Layout p live m base r array buf d count cap bytes)
    (fresh : Heap.Fresh (withBuffer live array (24 * count)) p.readable p.writable
      0 0 ptr bytes.length)
    (pc : t.pc = base + 1258) (held : Held r t.regs)
    (point : t.regs 8 = array + word (24 * d))
    (size : t.regs 20 = word bytes.length) (dst : t.regs 15 = ptr)
    (keep : Heap.Preserved (withBuffer live array (24 * count))
      (array + word (24 * d)) 24 m t.mem)
    (prepared : Output.Header t.mem (array + word (24 * d)) ptr ptr (ptr + word bytes.length))
    (data : ∀ i, ∀ hi : i < bytes.length, t.mem (ptr + word i) = bytes[i].toBitVec) :
    ∃ u, CheckedTrace p t u ∧ Ready base d r u.mem u ∧
      Result live r array buf ptr d count cap bytes m u.mem := by
  have mapped := keep.mapped (prior env.code) (env.apart env.code) env.image
  have inv : Text.Mapped (base + 0x2ab478#64) coreRV64InverseThree t.mem :=
    keep.mapped (prior env.constant) (env.apart env.constant) env.inverse
  have header := env.stackHeader.after (out := t.mem)
    (fun i hi => keep _ _ (prior (env.stack.field i 8 hi))
      ((env.apart env.stack).field i 8 hi))
  have field (i : Nat) (fits : i + 8 ≤ 1744) :=
    keep _ _ (prior (env.frame.field i 8 fits)) ((env.apart env.frame).field i 8 fits)
  have align : (r 2).toNat % 8 = 0 := by have := env.aligned; omega
  obtain ⟨_, write, wa, _⟩ := env.unused
  obtain ⟨u, trace, ready⟩ :=
    publish mapped env.access align env.read env.write env.sa write wa (env.apart env.frame)
      inv env.table (env.apart env.constant) header.1 header.2.1 rfl env.depth
      ((field 336 (by decide)).trans env.alt) ((field 344 (by decide)).trans env.last)
      held point size dst env.exec
  rw [← pc] at trace
  have same := ready.2.2.2.2.2.2.2
  exact ⟨u, trace, same.symm ▸ ready, same.symm ▸ env.result fresh keep prepared data⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Spare
