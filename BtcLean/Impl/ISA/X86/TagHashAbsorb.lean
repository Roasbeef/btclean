import BtcLean.Impl.ISA.X86.GoStage
import BtcLean.Impl.ISA.X86.TagHashNeeds
import BtcLean.Impl.ISA.X86.TagHashState
import BtcLean.Impl.ISA.X86.TagRuns

/-!
  # How TaggedHash feeds its SHA-256 state on x86-64

  The function writes the digest of the tag twice and then the message.

  Checked claims:
  * Every run from the reset to the last Write ends with a state whose message
    is the digest of the tag, the same digest and the message.
-/

namespace BtcLean.Impl.ISA.X86.TagHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.TagHash (Message)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g a tag len cap list link : Word}
  {depth e fee cost : Nat} {I : Word → Prop} {start first m : Memory} {s : State}
  {digest input : List UInt8}

/-- The routine did not write to a slice, so its bytes are the same. -/
theorem argument_same {src : Word} {n : Nat} {l : Segwit.Fields}
    (h : Kept p H layout sp g depth I start first l cost m)
    (source : Source p H ⟨sp, depth, layout.top⟩ first src n) (small : n < 2 ^ 64) :
    ShaReply.argument m src (word n) = ShaReply.argument first src (word n) := by
  have width : (word n).toNat = n := Nat.mod_eq_of_lt small
  unfold ShaReply.argument
  congr 1
  funext i
  exact congrArg UInt8.ofBitVec (h.same source i.val (by have := i.isLt; omega))

/-- The state absorbs the digest of the tag twice and the message. -/
theorem absorb (needs : Needs p lib H e fee I start) (deep : 8 + e ≤ depth)
    (h : Kept p H layout sp g depth I start first (hashed m a ++ saved tag len cap list link) cost
      s.mem)
    (run : Runs (here + 229) sp g s) (copy : ShaReply.argument m a 32 = digest)
    (message : Message p H ⟨sp, depth, layout.top⟩ first list input)
    (short : input.length + 64 < 2 ^ 61) :
    Served p lib (fun t => Runs (here + 390) sp g t ∧
      Kept p H layout sp g depth I start first
        [(272, 8, list), (136, 8, 0), (336, 8, 1), (296, 8, link)] cost t.mem ∧
      ShaStream.At t.mem (sp + word 144) (digest ++ digest ++ input)) s := by
  obtain ⟨row, size, room, source, bytes⟩ := message
  have user := needs.user
  have code := needs.code (btcdAMD64TaggedHashBase, btcdAMD64TaggedHash) (by simp [codes])
  have feeds := needs.code (btcdAMD64ShaWriteBase, btcdAMD64ShaWrite) (by simp [codes])
  have some' : 8 ≤ depth := by omega
  have long : digest.length = 32 := by rw [← copy]; simp [ShaReply.argument]
  refine .block (clear h.rebase code user some' run) fun u ⟨m1, k1, at_, u0⟩ => ?_
  have k1 := h.join k1
  refine reset k1 at_ user (needs.code _ (by simp [codes])) some' (by decide) u0
    (of_decide_eq_true rfl) fun t run k2 stream => ?_
  -- The digest of the tag at the offset 56 is a slice for Write.
  have lot {base ret : Word} {u : State} {m' : Memory} {c : Nat}
      (k : Kept p H layout sp g depth I start first (hashed m a ++ saved tag len cap list link) c
        m')
      (at_ : Enters base ret sp g m' u) :
      Source p H ⟨u.regs 4, e, 40⟩ u.mem (sp + word 56) digest.length ∧
        ShaReply.argument u.mem (sp + word 56) (word digest.length) = digest ∧
        DisjointRead (sp + word 144) 120 (sp + word 56) digest.length := by
    have k := k.entered at_ some'
    rw [long]
    refine ⟨k.lot at_ deep (by decide) (by decide), (copy_eq k).trans copy, ?_⟩
    exact k.frame.clear (.inr (by decide)) (show 56 + 32 ≤ 352 by decide)
      (show 144 + 120 ≤ 352 by decide)
  refine .block (feed k2 code user some' run) fun u ⟨at_, u0, u3, u1, u7⟩ => ?_
  obtain ⟨part, same, clear⟩ := lot k2 at_
  refine write (msg := []) (input := digest) needs.sha k2 at_ feeds deep (by decide) stream
    (by simp [long]) u0
    (by rw [u1, long]; rfl) (by rw [u7, long]; decide) (by rwa [u3]) (by rwa [u3]) (by rwa [u3])
    (of_decide_eq_true rfl) fun t run k3 stream => ?_
  refine .block (again k3 code user some' run) fun u ⟨at_, u0, u3, u1, u7⟩ => ?_
  obtain ⟨part, same, clear⟩ := lot k3 at_
  refine write (msg := digest) (input := digest) needs.sha k3 at_ feeds deep (by decide) stream
    (by simp [long]) u0
    (by rw [u1, long]; rfl) (by rw [u7, long]; decide) (by rwa [u3]) (by rwa [u3]) (by rwa [u3])
    (of_decide_eq_true rfl) fun t run k4 stream => ?_
  have k5 := peeked (k4.forget (l' := [(328, 8, list), (336, 8, 1), (296, 8, link)]) (by
    refine List.forall_mem_cons.mpr ⟨by field_mem, List.forall_mem_cons.mpr
      ⟨by field_mem, List.forall_mem_cons.mpr ⟨by field_mem, List.forall_mem_nil _⟩⟩⟩))
  refine .block (TagHash.message k5.rebase code user some' run (k5.source row))
    fun u ⟨m6, k6, at_, u0, u3, u1, u7⟩ => ?_
  have stream := stream_kept k6 stream
  have k6 := (k5.join k6).forget (l' := [(272, 8, list), (136, 8, 0), (336, 8, 1), (296, 8, link)])
    fun q mem => List.mem_append_right _ mem
  have load (off : Nat) (fits : off + 8 ≤ 24) := k5.load row off 8 fits
  have r0 := load 0 (by decide)
  rw [show list + BitVec.ofNat 64 0 = list from BitVec.add_zero list] at r0
  have u3 := u3.trans r0
  have u1 := (u1.trans (load 8 (by decide))).trans size
  have u7 := u7.trans (load 16 (by decide))
  have same : ShaReply.argument u.mem (readLE first list 8) (word input.length) = input :=
    (argument_same (k6.entered at_ some') source (by omega)).trans bytes
  refine write (msg := digest ++ digest) (input := input) needs.sha k6 at_ feeds deep (by decide)
    stream (by simp only [List.length_append, long]; omega) u0 u1 (by rw [u7]; exact room)
    (by rw [u3]; exact k6.passes at_ deep (by decide) (k6.source source))
    (by rw [u3]; exact h.frame.held.apart source.2.2 (show 144 + 120 ≤ 352 by decide))
    (by rw [u3]; exact same) (of_decide_eq_true rfl) fun t run k7 stream => .done ⟨run, ?_, stream⟩
  simpa using k7

end BtcLean.Impl.ISA.X86.TagHash
