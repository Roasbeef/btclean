import BtcLean.Impl.ISA.BlockImages.CoreParseAMD64
import BtcLean.Impl.ISA.RV64.Parse.StreamRead
import BtcLean.Impl.ISA.X86.Chain.Host
import BtcLean.Impl.ISA.X86.Parse.Parsed

/-!
  # Reading bytes from the stream in Core on x86-64

  `DataStream::read` copies the next bytes to the caller. It throws if the
  stream has too few bytes.

  Checked claims:
  * `leads_streamRead`: the copied bytes are the first ones of the stream, and
    the function throws exactly if there are too few.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since Spells add_sub_cancel_word ofNat_zero part_slice
  shown_slice copy_trans copy_keep changes_copy changes_parts)
open BtcLean.Impl.ISA.RV64.Parse (cost Room failRoom StreamAt StreamBlock streamLimit takeBytes)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {kind a b d fs : Word}
  {n size : Nat} {bs : List UInt8} {m : Memory} {r : Nat → Word} {f : Flags}

set_option maxRecDepth 65536 in
/-- `DataStream::read` with the stream `a` in RDI, the destination `d` in RSI and
the number of bytes in RDX. -/
theorem leads_streamRead (host : Host p lib fs) (fail : FailHost p H lib kind m)
    (code : Linked p CoreParseAMD64.image m) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 4168#64, 4176))
    (stackTaken : H.Owned m (r 4 - 4168#64) 4176) (feed : StreamAt (user p) H a b size bs m)
    (r7 : r 7 = a) (r6 : r 6 = d) (count : r 2 = BitVec.ofNat 64 n) (small : n < 2 ^ 64)
    (dst : Owned (reads p) (writes p) 1 (d, n)) (dstTaken : H.Owned m d n)
    (one : Apart (r 4 - 4168#64, 4176) (a, 32)) (two : Apart (r 4 - 4168#64, 4176) (b, size))
    (three : Apart (r 4 - 4168#64, 4176) (d, n)) (four : Apart (d, n) (a, 32))
    (five : Apart (d, n) (b, size)) (room : Room H m (failRoom + 1)) :
    Leads p lib ⟨coreAMD64StreamReadBase, r, f, m, fs⟩
      (Parsed H 0 ⟨coreAMD64StreamReadBase, r, f, m, fs⟩ a b size
        [(a, 32), (d, n), (r 4 - 4168#64, 4176)] bs (takeBytes n bs)
        fun xs _ heap => Spells d xs heap) := by
  subst r7 r6
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨⟨object, data, off, limit⟩, objectTaken, dataTaken, pos, fit, first, last, next,
    spells⟩ := feed
  change Owned (reads p) (writes p) 8 (r 7, 32) at object
  change Shown (reads p) 1 (b, size) at data
  have own : ∀ q ∈ [(r 7, 32), (r 6, n), (r 4 - 4168#64, 4176)], H.Owned m q.1 q.2 := by
    simpa using ⟨objectTaken, dstTaken, stackTaken⟩
  have code' := code .streamRead
  x_run code'
  refine leads_branch (fun h => ?_) fun h => ?_
  · obtain rfl : n = 0 := ofNat_zero small (by simpa using h)
    x_run code'
    x_run code'
    refine parsed_back (by x_fact) (by x_fact) (by x_keeps) (by x_fact) (rest := bs)
      (by simp [takeBytes]) (le_refl _) ((Since.changes (by region) own).less (by omega))
      (feed.since (.changes (S := [(r 4 - 4168#64, 4176)]) (by region) (by simpa)) (by simpa)
        (by simpa)) .nil
  · unfold streamLimit at limit
    x_run code'
    refine leads_branch (fun h => ?_) fun wide => ?_
    · have none : takeBytes n bs = none := ite_eq_right (by bv_omega)
      x_fail .streamRead using code fail from stackTaken, room
      exact .inr ⟨none, thrown⟩
    · x_run code'
      rw [add_sub_cancel_word]
      refine leads_branch (fun h => ?_) fun h => ?_
      · have none : takeBytes n bs = none := ite_eq_right (by bv_omega)
        x_fail .streamRead using code fail from stackTaken, room
        exact .inr ⟨none, thrown⟩
      · have enough : n ≤ bs.length := by bv_omega
        have src : Shown (reads p) 1 (b + BitVec.ofNat 64 pos, n) := shown_slice data (by omega)
        have offStack : Apart (r 4 - 4168#64, 4176) (b + BitVec.ofNat 64 pos, n) :=
          two.mono_right (part_slice (by omega))
        have offDst : Apart (r 6, n) (b + BitVec.ofNat 64 pos, n) :=
          five.mono_right (part_slice (by omega))
        x_run code'
        x_call (leads_copy (n := n) bytes) with q m2 changes ⟨_, copied⟩
        have all : Changes [(r 7, 32), (r 6, n), (r 4 - 4168#64, 4176)] m m2 := by region
        have arrived : Copy m m2 (r 6) (b + BitVec.ofNat 64 pos) n := copy_trans copied
          (changes_copy (rs := [(r 4 - 4168#64, 4176)]) (by region) (by simpa using offStack))
        have finish {u : Nat → Word} {g : Flags} {heap : Memory} {k : Nat} {x : Word}
            (stores : Changes [(r 7, 32)] m2 heap) (at_ : x = readLE m (r 4) 8)
            (top : u 4 = r 4 + 8#64) (kept : Keeps saved u r) (df : Forward u)
            (first : readLE heap (r 7) 8 = b)
            (last : readLE heap (r 7 + 8#64) 8 = b + BitVec.ofNat 64 (k + (bs.length - n)))
            (next : readLE heap (r 7 + 24#64) 8 = BitVec.ofNat 64 k)
            (place : k = pos + n ∨ k = 0 ∧ bs.length = n) :
            Leads p lib ⟨x, u, g, heap, fs⟩
              (Parsed H 0 ⟨coreAMD64StreamReadBase, r, f, m, fs⟩ (r 7) b size
                [(r 7, 32), (r 6, n), (r 4 - 4168#64, 4176)] bs (takeBytes n bs)
                fun xs _ heap => Spells (r 6) xs heap) := by
          have since := (Since.changes (H := H) (all.trans (changes_parts stores
            (by simpa using .inl .refl))) own).less (d := cost 0 bs (bs.drop n)) (Nat.zero_le _)
          have block : Copy m heap b b size := changes_copy (rs :=
            [(r 7, 32), (r 6, n), (r 4 - 4168#64, 4176)])
            (all.trans (changes_parts stores (by simpa using .inl .refl)))
            (by simpa using ⟨off, five, two⟩)
          refine parsed_back at_ top kept df (ite_eq_left enough) (by simp) since
            (StreamBlock.advance ⟨object, data, off, limit⟩ spells fit enough block
              (since.owned objectTaken) (since.owned dataTaken) first last next place) ?_
          exact (spells.take n).moved (copy_keep arrived stores (by simpa using four.symm))
            (by simp)
        have code' := code .streamRead
        x_run code'
        rw [add_sub_cancel_word]
        refine leads_branch (fun h => ?_) fun h => ?_
        · have full : bs.length = n := by bv_omega
          x_run code'
          refine leads_branch (fun empty => ?_) fun _ => ?_
          · bv_omega
          · x_run code'
            x_run code'
            refine finish (k := 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inr ⟨rfl, full⟩) <;> try x_fact
            simp [full]
        · x_run code'
          x_run code'
          refine finish (k := pos + n) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inl rfl) <;> try x_fact
          · rw [show pos + n + (bs.length - n) = pos + bs.length by omega]
          · rw [BitVec.ofNat_add]

end BtcLean.Impl.ISA.X86.Parse
