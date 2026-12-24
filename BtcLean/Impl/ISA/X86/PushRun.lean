import BtcLean.Impl.ISA.X86.PushBlocks
import BtcLean.Impl.ISA.X86.PushNeeds

/-!
  # The whole call of pushEncoding on x86-64

  The routine returns the push of a signature as Script encodes it.

  Checked claims:
  * Every run returns a new buffer that holds the push of the signature. The
    signature has at most 520 bytes, which is the element limit of Script.
  * The routine changes only its frame, the argument slots and this buffer.
-/

namespace BtcLean.Impl.ISA.X86.Push

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Spend (signatureHeader_length signaturePush signaturePush_length)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (pushEncoding)

variable {p : Permissions} {lib : Library} {H : GoHeap} {src : Word} {depth : Nat}
  {I : Word → Prop} {start : Memory} {sig : List UInt8} {s : State}

/-- The return addresses in the routine are canonical. -/
private theorem canonical {k : Nat} (small : k ≤ 389) : (here + word k).toNat < 2 ^ 47 := by
  have base : here.toNat = 0x78ce80 := by decide
  rw [BitVec.toNat_add, base, word, BitVec.toNat_ofNat]
  omega

/-- The registers hold a slice of a new buffer with the push of `sig`. -/
def Built (p : Permissions) (H : GoHeap) (sig : List UInt8) (r : Nat → Word) (m heap : Memory) :
    Prop :=
  New p H (r 0) (pushEncoding sig).length m heap ∧ r 3 = word (pushEncoding sig).length ∧
    r 1 = word (pushEncoding sig).length ∧ Stored (r 0) (pushEncoding sig) heap

/-- Every run of pushEncoding returns the push of the signature. -/
theorem pushEncoding_run {d : Nat}
    (enter : GoEnter p H depth 32 here btcdAMD64PushEncoding I start s)
    (needs : Needs p lib H d I start) (deep : 88 + d ≤ depth)
    (source : Source p H ⟨s.regs 4, depth, 32⟩ s.mem src sig.length)
    (stored : Stored src sig s.mem) (ptr : s.regs 0 = src) (len : s.regs 3 = word sig.length)
    (limit : sig.length ≤ 520) (room : H.charge (pushEncoding sig).length ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ Built p H sig t.regs s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 24)]
        (H.charge (pushEncoding sig).length) s.mem t.mem) s := by
  have low : layout.frame ≤ depth := (Nat.le_add_right 88 d).trans deep
  have kept := Kept.opening (L := layout) (d := d) enter deep (by decide)
  have top : s.regs 4 - word 88 + word 88 = s.regs 4 := BitVec.sub_add_cancel _ _
  have up : s.regs 4 - word 88 + word 96 = s.regs 4 + 8 := by rw [word, word]; bv_decide
  have run : Runs here (s.regs 4 - word 88 + word 88) (s.regs 14) s := by
    rw [top]
    exact enter.run
  have total : (pushEncoding sig).length = width sig.length + sig.length :=
    signaturePush_length limit
  have head : (Spend.signatureHeader sig).length = width sig.length := signatureHeader_length limit
  have few : width sig.length ≤ 3 := by unfold width; split_ifs <;> decide
  have inner : Source p H ⟨s.regs 4 - word 88, d, layout.top⟩ s.mem src sig.length :=
    source.callee (k := 88) enter.frame.held deep (show 88 + 8 + 24 ≤ 88 + 32 by decide)
  obtain ⟨e, stack, slices⟩ := needs.slices
  refine .block (reserve kept needs.code needs.user (by omega) run ptr len limit)
    fun t ⟨q, k, at_, type, lenAt, capAt⟩ => ?_
  rw [← total] at k capAt
  refine k.slice (k := .byte) slices at_ needs.make stack
    (canonical (by unfold site; split_ifs <;> decide)) needs.type type lenAt capAt (Nat.zero_le _)
    (by omega) (by simpa [GoElement.width] using room) (of_decide_eq_true rfl) (by decide)
    fun u run k own fresh => ?_
  simp only [GoElement.width, Nat.one_mul, Nat.zero_add] at k own fresh
  refine .block (fill k needs.code needs.user run rfl own fresh.free limit total)
    fun v ⟨run, base, headAt, lenAt, capAt, k, own, stored'⟩ => ?_
  rw [total] at k capAt
  refine .block (copy k needs.code needs.user (by omega) run base headAt lenAt capAt)
    fun w ⟨q, k', at_, dst, from', count⟩ => ?_
  have k := k.join k'
  refine k.append needs.copies at_ needs.move (by omega) (canonical (k := 325) (by decide))
    (own.after k'.effect.grown) fresh.free
    (fun i hi => (k'.same (.owned own) i (by omega)).trans (stored' i hi))
    (by rw [dst, head]) from' count (by omega) (by omega) (k.source inner)
    (fun i hi => (k.same inner i hi).trans (stored i hi)) fun x run k own stored => ?_
  rw [← signaturePush limit] at stored
  rw [← total] at k
  refine .block (leave k needs.code needs.user enter.canonical run)
    fun y ⟨run, r0, r3, r1, mem⟩ => .done ⟨by rwa [up] at run, ?_, ?_⟩
  · unfold Built
    rw [r0, mem]
    exact ⟨New.of_owned own fresh.free, r3, r1, stored⟩
  rw [mem]
  exact Kept.close enter k low

end BtcLean.Impl.ISA.X86.Push
