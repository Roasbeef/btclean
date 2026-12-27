import BtcLean.Impl.ISA.RV64.TagHashNeeds
import BtcLean.Impl.ISA.RV64.TagHashState
import BtcLean.Impl.ISA.TagMessage

/-!
  # How TaggedHash feeds its SHA-256 state on RV64

  The function writes the digest of the tag twice and then the message.

  Checked claims:
  * Every run from the reset to the last Write ends with a state whose message
    is the digest of the tag, the same digest and the message.
-/

namespace BtcLean.Impl.ISA.RV64.TagHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Method (Enters Layout Runs)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.TagHash (Message)
open BtcLean.Impl.ISA.Taproot (quad words)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g a tag len cap list link : Word}
  {depth e fee cost : Nat} {I : Word → Prop} {start first m : Memory} {l : Segwit.Fields}
  {s : State} {digest input : List UInt8}

local notation "On" => Stage p H layout [] sp g depth I start first

/-- The routine did not write to a slice, so its bytes are the same. -/
theorem argument_same {src : Word} {n : Nat} (b : On l cost m)
    (source : Source p H ⟨sp, depth, layout.top⟩ first src n) (small : n < 2 ^ 64) :
    ShaReply.argument m src (word n) = ShaReply.argument first src (word n) := by
  have width : (word n).toNat = n := Nat.mod_eq_of_lt small
  unfold ShaReply.argument
  congr 1
  funext i
  exact congrArg UInt8.ofBitVec (b.same source nofun i.val (by have := i.isLt; omega))

/-- The state absorbs the digest of the tag twice and the message. -/
theorem absorb (needs : Needs p lib H e fee I start) (deep : e ≤ depth)
    (b : On (quad 64 (words m a) ++ saved tag len cap list link) cost s.mem)
    (run : Runs (here + 434) sp g s) (copy : ShaReply.argument m a 32 = digest)
    (even : list.toNat % 8 = 0) (legal : (readLE first (list + 16) 8).toNat < 2 ^ 63)
    (message : Message p H ⟨sp, depth, layout.top⟩ first list input)
    (short : input.length + 64 < 2 ^ 61) :
    Served p lib (fun t => Runs (here + 562) sp g t ∧
      On [(280, 8, list), (144, 8, 0), (336, 8, 1), (0, 8, link)] cost t.mem ∧
      ShaStream.At t.mem (sp + word 152) (digest ++ digest ++ input)) s := by
  obtain ⟨row, size, room, source, bytes⟩ := message
  have code := needs.code (btcdRV64TaggedHashBase, btcdRV64TaggedHash) (by simp [codes])
  have feeds := needs.code (btcdRV64ShaWriteBase, btcdRV64ShaWrite) (by simp [codes])
  have jump := needs.code writeJump (by simp [codes])
  have long : digest.length = 32 := by rw [← copy]; simp [ShaReply.argument]
  refine .block (clear b code (needs.code _ (by simp [codes])) run) fun u ⟨b1, at_, u10⟩ => ?_
  refine reset b1 at_ (needs.code _ (by simp [codes])) (by decide) u10
    (of_decide_eq_true rfl) fun t run b2 stream => ?_
  -- The digest of the tag at the offset 64 is a slice for Write.
  have lot {q : Memory} (b : On (quad 64 (words m a) ++ saved tag len cap list link) cost q) :
      Source p H ⟨sp, e, 40⟩ q (sp + word 64) digest.length ∧
        ShaReply.argument q (sp + word 64) (word digest.length) = digest ∧
        DisjointRead (sp + word 152) 120 (sp + word 64) digest.length := by
    rw [long]
    refine ⟨.owned ((b.kept.frame.enter deep le_rfl).object (by decide)
      (show 64 + 32 ≤ 352 by decide)), (copy_eq b).trans copy, ?_⟩
    exact b.kept.frame.clear (.inr (by decide)) (show 64 + 32 ≤ 352 by decide)
      (show 152 + 120 ≤ 352 by decide)
  refine .block (feed b2 code jump run) fun u ⟨b2, same, at_, u10, u11, u12, u13⟩ => ?_
  obtain ⟨part, bytes', clear⟩ := lot b2
  rw [← same] at stream
  refine write (msg := []) (input := digest) needs.sha b2 at_ feeds deep (by decide) stream
    (by simp [long]) u10 (by rw [u12, long]; rfl) (by rw [u13, long]; decide) (by rw [u13]; decide)
    (by rwa [u11]) (by rwa [u11]) (by rwa [u11]) (of_decide_eq_true rfl) fun t run b3 stream => ?_
  refine .block (again b3 code jump run) fun u ⟨b3, same, at_, u10, u11, u12, u13⟩ => ?_
  obtain ⟨part, bytes', clear⟩ := lot b3
  rw [← same] at stream
  refine write (msg := digest) (input := digest) needs.sha b3 at_ feeds deep (by decide) stream
    (by simp [long]) u10 (by rw [u12, long]; rfl) (by rw [u13, long]; decide) (by rw [u13]; decide)
    (by rwa [u11]) (by rwa [u11]) (by rwa [u11]) (of_decide_eq_true rfl) fun t run b4 stream => ?_
  have b5 := peeked (b4.forget (l' := [(328, 8, list), (336, 8, 1), (0, 8, link)]) (by
    refine List.forall_mem_cons.mpr ⟨by field_mem, List.forall_mem_cons.mpr
      ⟨by field_mem, List.forall_mem_cons.mpr ⟨by field_mem, List.forall_mem_nil _⟩⟩⟩))
  refine .block (TagHash.message b5 code jump run even row)
    fun u ⟨b6, at_, u10, u11, u12, u13⟩ => ?_
  have stream := stream_kept b6 stream
  have b6 := b6.forget (l' := [(280, 8, list), (144, 8, 0), (336, 8, 1), (0, 8, link)])
    fun q mem => List.mem_append_right _ mem
  have same : ShaReply.argument u.mem (readLE first list 8) (word input.length) = input :=
    (argument_same b6 source (by omega)).trans bytes
  have inner := (b6.source source).enter (top := 40) b6.kept.frame deep (show 40 ≤ 352 by decide)
  refine write (msg := digest ++ digest) (input := input) needs.sha b6 at_ feeds deep (by decide)
    stream (by simp only [List.length_append, long]; omega) u10 (u12.trans size)
    (by rw [u13]; exact room) (by rw [u13]; exact legal)
    (by rw [u11]; exact inner)
    (by rw [u11]; exact b.kept.frame.held.apart source.2.2 (show 152 + 120 ≤ 352 by decide))
    (by rw [u11]; exact same) (of_decide_eq_true rfl)
    fun t run b7 stream => .done ⟨run, b7, stream⟩

end BtcLean.Impl.ISA.RV64.TagHash
