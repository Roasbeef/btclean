import BtcLean.Impl.ISA.ShaStreamSame
import BtcLean.Impl.ISA.X86.GoSha256.Write
import BtcLean.Impl.ISA.X86.HashMachine

/-!
  # The code of the Write method of btcd's SHA-256 digest on x86-64 meets its contract

  Checked claims:
  * From a legal call the linked code returns with a nil error, and the digest covers the new
    bytes for every message that it covered before.
-/

namespace BtcLean.Impl.ISA.X86.HashMachine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.HashRanges (below args guard guard_off hits_span safe_apart)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Symbolic (Shown Owned)
open BtcLean.Impl.ISA.Tokenizer (word)
open HashRanges
open Wide

variable {p : Permissions} {H : GoHeap} {lib : Library} {s : State} {I : Word → Prop}
  {start : Memory} {depth : Nat} {msg input : List UInt8}

/-- The object of a digest is apart from the stack, the stack bound and the mark. -/
theorem sink_apart {d : Word} {top n k : Nat}
    (f : GoFrame p H ⟨s.regs 4, depth, top⟩ (s.regs 14) I start s.mem) (marks : H.marks)
    (sink : GoSink p H ⟨s.regs 4, depth, top⟩ I d msg s.mem)
    (deep : n ≤ depth) (fits : 8 + k ≤ top) :
    Apart (s.regs 4 - BitVec.ofNat 64 n, n + (8 + k)) (d, 120) ∧
      Apart (s.regs 14 + 16#64, 8) (d, 120) ∧ Apart (d, 120) (s.regs 14 + 216#64, 1) := by
  refine ⟨whole_apart f (hits_span sink.off) deep fits, fun x hit other => ?_,
    safe_apart f marks (hits_span sink.safe)⟩
  have away := sink.apart x (hits_span f.guard.2.2 x hit)
  exact absurd other (not_lt.mpr away)

/-- The code of Write returns with the reply of the specification. -/
theorem leads_write (u : X86.Canonical p) (prog : HashProgram p s.fsBase (s.regs 14) s.mem)
    (marks : H.marks) (low : ∀ x, H.records x → x.toNat < H.floor) (df : Forward s.regs)
    (enter : GoEnter p H depth 40 btcdAMD64ShaWriteBase btcdAMD64ShaWrite I start s)
    (sink : GoSink p H ⟨s.regs 4, depth, 40⟩ I (s.regs 0) msg s.mem)
    (fits : msg.length + input.length < 2 ^ 61) (size : s.regs 1 = word input.length)
    (room : input.length ≤ (s.regs 7).toNat) (legal : (s.regs 7).toNat < 2 ^ 63)
    (source : Source p H ⟨s.regs 4, depth, 40⟩ s.mem (s.regs 3) input.length)
    (clear : Clear [(s.regs 0, 120)] (s.regs 3) input.length)
    (deep : 1192 ≤ depth) : Leads p lib s (HashReplied p H s) := by
  have f' := enter.frame
  have f := frame u f'
  have at_ := enter.run.pc
  have zero := And.intro enter.run.low enter.run.high
  have link := enter.canonical
  have number : (s.regs 1).toNat = input.length := by
    rw [size, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have count : slice s.mem (s.regs 3) input.length = sliced s 3 1 := by
    rw [sliced, Core.Sha.argument_slice, number]
  obtain ⟨sd, gd, -⟩ := sink_apart (n := 480) (k := 32) f' marks sink (by omega) (by decide)
  have digest : Owned (reads p) (writes p) 8 (s.regs 0, 120) :=
    ⟨⟨sink.aligned, u.read sink.read⟩, u.write sink.write⟩
  have below := below (n := 480) f (by omega) (by decide)
  have args := args (k := 32) f (by decide)
  obtain ⟨pc, r, g, m, fs⟩ := s
  dsimp only at *
  subst at_
  refine (alone (GoSha256.leads_write prog.hash160.sha idle_frozen {
    link := link
    df := df
    stack := below
    top := HashRanges.link f (by decide)
    args := args
    guard := guard f
    room := HashRanges.room f rfl rfl (by omega)
    digest := digest
    src := ⟨Nat.mod_one _, u.read source.1⟩
    count := size
    cap := cap_eq _
    fits := room
    small := legal
    stream := sink.stream
    total := by omega
    apart := three (whole_apart (n := 480) (k := 32) f (guard_off f) (by omega) (by decide)) sd gd
    spare := three (whole_apart (n := 480) (k := 32) f (hits_span source.2.2) (by omega)
      (by decide)).symm
      (Apart.of_reads (clear _ (List.mem_singleton_self _))).symm sd })).mono
    fun t ⟨done, turn⟩ => ?_
  obtain ⟨-, one, two, stream⟩ := done.out
  refine {
    back := returned_back zero done
    still := ⟨done.tls, turn⟩
    fixed := fun x no _ => frozen_changes (p := p) done.changes (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨digest.write, below.write, args.write⟩) x fun write => no write.2
    write := fun _ => ⟨⟨one, two⟩, fun other before _ =>
        sink.stream.append_same before (count ▸ stream),
      effect (n := 480) f' marks low (by omega) (done.changes.mono (by simp)) fun x mine => ?_⟩
    sum := other (a := btcdAMD64ShaWriteBase) rfl (by decide)
    sha256 := other (a := btcdAMD64ShaWriteBase) rfl (by decide)
    ripemd160 := other (a := btcdAMD64ShaWriteBase) rfl (by decide)
    sha1 := other (a := btcdAMD64ShaWriteBase) rfl (by decide)
    hash160 := other (a := btcdAMD64ShaWriteBase) rfl (by decide) }
  intro q mem
  rcases List.mem_cons.mp mem with rfl | mem
  · by_contra! inside
    dsimp only at inside
    have bad := (sink.safe.2 _ inside).user
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
    exact bad mine
  · obtain rfl := List.mem_singleton.mp mem
    exact f'.held.off_high (off := 8) (f'.held.records x mine) (by dsimp only; omega)

end BtcLean.Impl.ISA.X86.HashMachine
