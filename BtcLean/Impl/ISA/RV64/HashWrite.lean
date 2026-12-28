import BtcLean.Impl.ISA.RV64.GoSha256.Write
import BtcLean.Impl.ISA.RV64.HashMachine
import BtcLean.Impl.ISA.ShaStreamSame

/-!
  # The code of the Write method of btcd's SHA-256 digest on RV64 meets its contract

  Checked claims:
  * From a legal call the linked code returns with a nil error, and the digest covers the new
    bytes for every message that it covered before.
-/

namespace BtcLean.Impl.ISA.RV64.HashMachine

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Symbolic (Shown Owned)
open BtcLean.Impl.ISA.Tokenizer (word)
open HashRanges
open Wide

variable {p : Permissions} {A : GoBump writerAssert} {lib : Library} {s : State}
  {I : Word → Prop} {start : Memory} {depth : Nat} {msg input : List UInt8}

/-- The object of a digest is apart from the stack area, the stack bound and the mark. -/
theorem sink_apart {d : Word} {top n k : Nat}
    (f : GoFrame p A.strict ⟨s.regs 2, depth, top⟩ (s.regs 27) I start s.mem) (marks : A.marks)
    (sink : GoSink p A.strict ⟨s.regs 2, depth, top⟩ I d msg s.mem)
    (deep : n ≤ depth) (fits : 8 + k ≤ top) :
    Apart (s.regs 2 - BitVec.ofNat 64 n, n) (d, 120) ∧ Apart (s.regs 2 + 8#64, k) (d, 120) ∧
      Apart (s.regs 27 + 16#64, 8) (d, 120) ∧ Apart (d, 120) (s.regs 27 + 216#64, 1) := by
  refine ⟨below_apart f (hits_span sink.off) deep, args_apart f (hits_span sink.off) fits,
    fun x hit other => ?_, safe_apart f marks (hits_span sink.safe)⟩
  have away := sink.apart x (hits_span f.guard.2.2 x hit)
  exact absurd other (not_lt.mpr away)

/-- The code of Write returns with the reply of the specification. -/
theorem leads_write (prog : HashProgram p s.mem) (marks : A.marks)
    (enter : GoEnter p A.strict depth 40 btcdRV64ShaWriteBase btcdRV64ShaWrite I start s)
    (sink : GoSink p A.strict ⟨s.regs 2, depth, 40⟩ I (s.regs 10) msg s.mem)
    (fits : msg.length + input.length < 2 ^ 61) (size : s.regs 12 = word input.length)
    (room : input.length ≤ (s.regs 13).toNat) (legal : (s.regs 13).toNat < 2 ^ 63)
    (source : Source p A.strict ⟨s.regs 2, depth, 40⟩ s.mem (s.regs 11) input.length)
    (clear : Clear [(s.regs 10, 120)] (s.regs 11) input.length)
    (deep : 840 ≤ depth) : Leads p lib s (HashReplied p A.strict s) := by
  have link := link_even enter.even
  have f := enter.frame
  have at_ := enter.pc
  have number : (s.regs 12).toNat = input.length := by
    rw [size, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have count : slice s.mem (s.regs 11) input.length = sliced s 11 12 := by
    rw [sliced, Core.Sha.argument_slice, number]
  obtain ⟨sd, ad, gd, -⟩ := sink_apart (n := 160) (k := 32) f marks sink (by omega) (by decide)
  have digest : Owned p.readable p.writable 8 (s.regs 10, 120) :=
    ⟨⟨sink.aligned, sink.read⟩, sink.write⟩
  have below := below (n := 160) f (by omega) (by decide)
  have args := HashRanges.args (k := 32) f (by decide)
  obtain ⟨pc, r, m⟩ := s
  dsimp only at *
  subst at_
  refine (alone (GoSha256.leads_write prog.hash160.sha idle_frozen {
    link := link
    stack := below
    args := args
    guard := guard f
    room := HashRanges.room f rfl rfl (by omega)
    digest := digest
    src := ⟨Nat.mod_one _, source.1⟩
    count := size
    cap := cap_eq _
    fits := room
    small := legal
    stream := sink.stream
    total := by omega
    apart := four (below_args f (by omega) (by decide)) (below_apart f (guard_off f) (by omega)) sd
      (args_apart f (guard_off f) (by decide)) ad gd
    spare := four (below_apart f (hits_span source.2.2) (by omega)).symm
      (args_apart f (hits_span source.2.2) (by decide)).symm
      (Apart.of_reads (clear _ (List.mem_singleton_self _))).symm
      (below_args f (by omega) (by decide)) sd ad })).mono fun t done => ?_
  obtain ⟨pc, sp, g, changes, -, one, two, stream⟩ := done
  refine {
    back := ⟨pc, sp, g⟩
    fixed := fun x no _ => fixed_of changes (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨digest.write, below.write, args.write⟩) x no
    write := fun _ => ⟨⟨one, two⟩, fun other before _ =>
        sink.stream.append_same before (count ▸ stream),
      effect f marks (n := 160) (by omega) (changes.mono (by simp)) fun x mine => ?_⟩
    sum := other (a := btcdRV64ShaWriteBase) rfl (by decide)
    sha256 := other (a := btcdRV64ShaWriteBase) rfl (by decide)
    ripemd160 := other (a := btcdRV64ShaWriteBase) rfl (by decide)
    sha1 := other (a := btcdRV64ShaWriteBase) rfl (by decide)
    hash160 := other (a := btcdRV64ShaWriteBase) rfl (by decide) }
  intro q mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact Runtime.owned sink.toGoOwned mine _ (List.mem_singleton_self _)
  · exact Runtime.slot_off (off := 8) (k := 32) f (by dsimp only; omega) mine _ mem

end BtcLean.Impl.ISA.RV64.HashMachine
