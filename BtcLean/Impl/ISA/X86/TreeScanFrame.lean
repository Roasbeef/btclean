import BtcLean.Impl.ISA.X86.PayToHashWrongFrame
import BtcLean.Impl.ISA.X86.ScanChecked

/-!
  # The frame of ScriptHasOpSuccess on x86-64

  btcd looks for an OP_SUCCESS opcode in a tapscript before it checks that the
  script parses. This module treats the frames of the scanner and the tokenizer
  as one frame of 224 bytes.

  Checked claims:
  * The search changes only this frame, the word below it and an argument slot.
  * On a script without a truncated push before the first OP_SUCCESS every run
    returns the verdict of the independent scan.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Scan (Framed found)
open BtcLean.Impl.ISA.Segwit (Avoid Fields)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)
open BtcLean.Script (OpSuccessScan.scan)

set_option maxRecDepth 32768

/-- The frames of the scanner and the tokenizer together. -/
def scanLayout : Layout := ⟨224, 16⟩

variable {p : Permissions} {H : GoHeap} {depth top : Nat} {I : Word → Prop}
  {start m out : Memory} {s : State} {bytes : List UInt8} {n g data : Word}

/-- The scanner's local frame starts above the frame of the tokenizer. -/
theorem scan_bottom : Scan.bottom (n + word 120) = n - word 8 := by
  simp only [Scan.bottom, Next.frame, word]
  bv_omega

/-- The scanner changes only the frame, the word below it and an argument
slot. -/
theorem scan_changes (kept : Framed m out (Scan.bottom (n + word 120)) 248)
    (link : readLE out (n + word 224) 8 = readLE m (n + word 224) 8) :
    Changes [(n - word 8, 8), (n + word 0, 224), (n + word 232, 8)] m out := by
  rw [scan_bottom] at kept
  intro x out_
  have low : 8 ≤ (x - (n - word 8)).toNat := out_ _ (.head _)
  have deep : 224 ≤ (x - (n + word 0)).toNat := out_ _ (.tail _ (.head _))
  have args : 8 ≤ (x - (n + word 232)).toNat := out_ _ (.tail _ (.tail _ (.head _)))
  obtain ⟨t, small, rfl⟩ : ∃ t < 2 ^ 64, x = n + word t :=
    ⟨(x - n).toNat, (x - n).isLt, by
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
  have gap (k : Nat) (le : k < 2 ^ 64) : (n + word t - (n + word k)).toNat =
      (t + (2 ^ 64 - k)) % 2 ^ 64 := by
    rw [word, word, show n + BitVec.ofNat 64 t - (n + BitVec.ofNat 64 k) =
      BitVec.ofNat 64 t - BitVec.ofNat 64 k by bv_omega, BitVec.toNat_sub, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  have below : (n + word t - (n - word 8)).toNat = (t + 8) % 2 ^ 64 := by
    rw [word, word, show n + BitVec.ofNat 64 t - (n - BitVec.ofNat 64 8) =
      BitVec.ofNat 64 t + BitVec.ofNat 64 8 by bv_omega, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  rw [gap _ (by decide)] at deep args
  rw [below] at low
  by_cases own : t < 232
  · have same : out (n + word 224 + word (t - 224)) = m (n + word 224 + word (t - 224)) := by
      rw [← BtcLean.Impl.ISA.readLE_byte out _ (w := 8) le_rfl (by omega),
        ← BtcLean.Impl.ISA.readLE_byte m _ (w := 8) le_rfl (by omega), link]
    have at_ : n + word 224 + word (t - 224) = n + word t := by
      rw [BitVec.add_assoc]
      congr 1
      rw [word, word, word, ← BitVec.ofNat_add]
      congr 1
      omega
    rwa [at_] at same
  have eq := kept (n + word t) 1 fun j lt => by
    obtain rfl : j = 0 := by omega
    rw [show n + word t + BitVec.ofNat 64 0 = n + word t from BitVec.add_zero _, below]
    omega
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The changes lie in the frame. -/
theorem scan_places (w : Word × Nat)
    (mem : w ∈ [(n - word 8, 8), (n + word 0, 224), (n + word 232, 8)]) :
    Inside w (n - word 8, 8) ∨ ∃ r ∈ [(0, 224), (232, 8)], Inside w (n + word r.1, r.2) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact .inl (.refl _)
  · exact .inr ⟨(0, 224), .head _, .refl _⟩
  · exact .inr ⟨(232, 8), .tail _ (.head _), .refl _⟩

/-- The scanner and the tokenizer have what they need below the frame of the
caller. -/
theorem scan_access (f : GoFrame p H ⟨n + word 224, depth, top⟩ g I start m)
    (deep : 232 ≤ depth) (args : 16 ≤ top) (user : Canonical p) (tables : Opcodes p I start)
    (scan : Linked p I start (btcdAMD64ScanBase, btcdAMD64Scan))
    (next : Linked p I start (btcdAMD64NextBase, btcdAMD64Next))
    (source : Source p H ⟨n + word 224, depth, top⟩ m data bytes.length) :
    Scan.Access p (n + word 120) g data bytes := by
  have whole : n + word 224 - word 232 = Scan.bottom (n + word 120) := by
    rw [scan_bottom]
    simp only [word]
    bv_omega
  have frame {b : Word} {k : Nat} (span : Span (StackArea.Off ⟨n + word 224, depth, top⟩) b k) :
      DisjointRead (Scan.bottom (n + word 120)) 248 b k := by
    have := f.held.apart_low (k := 232) (n := 248) span deep (by dsimp only; omega)
    rwa [← whole]
  have input {b : Word} {k : Nat} (span : Span I b k) := frame (span.mono f.off)
  have slots {P : Word → Prop} (held : Span P (n + word 224 - word depth) (depth + top)) :
      Span P (Scan.bottom (n + word 120)) 248 := by
    rw [← whole]
    exact f.held.low held (k := 232) (n := 248) deep (by dsimp only; omega)
  have safe : Span I btcdAMD64SuccessBase 256 := tables.hits.mono fun _ h => h.2
  exact {
    scan := scan.1
    next := next.1
    read := user.read (slots f.held.read)
    write := user.write (slots f.held.write)
    scanText := input scan.2.1
    code := input next.2.1
    tables := ⟨frame source.2.2, input (tables.slot.mono fun _ h => h.2),
      input (tables.records.mono fun _ h => h.2), input safe⟩
    guard := user.read f.guard.2.1
    safe := input f.guard.2.2
    barrier := user.read (tables.barrier.mono fun _ h => h.1)
    flag := input (tables.barrier.mono fun _ h => h.2)
    lookup := fun i lt => (tables.lookup user source.1 _).1
    opcode := fun op => (tables.lookup user source.1 op).2
    hit := fun op => by
      have := (tables.hits.mono fun _ h => h.1).field op.toBitVec.toNat 1 op.toBitVec.isLt
      rw [show BitVec.ofNat 64 op.toBitVec.toNat = op.toBitVec.zeroExtend 64 from
        BitVec.eq_of_toNat_eq (by simp)] at this
      exact user.read this }

/-- The guard of the stack lies below the frame of the scanner. -/
theorem scan_guard (f : GoFrame p H ⟨n + word 224, depth, top⟩ g I start m)
    (deep : 232 ≤ depth) :
    (readLE m (g + 16) 8).toNat < (n + word 120 - 8).toNat := by
  have bound : (readLE start (g + 16) 8).toNat + depth ≤ (n + word 224).toNat := f.bound
  rw [f.read f.guard.2.2, show n + word 120 - 8 = n + word 224 - word 112 by
    simp only [word]
    bv_omega, StackArea.below_nat (by omega)]
  omega

/-- Without a truncated push before the first OP_SUCCESS every run returns the
verdict of the scan. -/
theorem scan_whole
    (enter : GoEnter p H depth 24 btcdAMD64ScanBase btcdAMD64Scan I start s)
    (next : Linked p I start (btcdAMD64NextBase, btcdAMD64Next))
    (scan : Linked p I start (btcdAMD64ScanBase, btcdAMD64Scan))
    (user : Canonical p) (tables : Opcodes p I start) (deep : 232 ≤ depth)
    (r3 : s.regs 3 = word bytes.length) (small : bytes.length < 2 ^ 31)
    (room : bytes.length ≤ (s.regs 1).toNat ∧ (s.regs 1).toNat < 2 ^ 63)
    (source : Source p H ⟨s.regs 4, depth, 24⟩ s.mem (s.regs 0) bytes.length)
    (stored : Stored (s.regs 0) bytes s.mem) (valid : OpSuccessScan.scan bytes ≠ .malformed) :
    CheckedArrives p s fun t => Back s t ∧ t.regs 0 = (if found bytes then 1 else 0) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 16)] 0 s.mem t.mem := by
  obtain ⟨n, place⟩ : ∃ n, s.regs 4 - word 224 = n := ⟨_, rfl⟩
  have up : n + word 224 = s.regs 4 := by rw [← place, BitVec.sub_add_cancel]
  have frame : Scan.frame (s.regs 4) = n + word 120 := by
    rw [← up, Scan.frame]
    simp only [word]
    bv_omega
  have access := scan_access (n := n) (by rw [up]; exact enter.frame) deep (by decide) user tables
    scan next (by rw [up]; exact source)
  rw [← frame] at access
  have run := (Scan.returns_checked (f := s.flags) (fs := s.fsBase) access (scan.now enter.frame)
    (next.now enter.frame)
    (by rw [frame]; exact scan_guard (by rw [up]; exact enter.frame) deep) enter.canonical
    enter.run.low enter.run.high r3 (tables.now enter.frame).2 stored (tables.now enter.frame).1
    small room.1 room.2 valid).arrives
  have same : (⟨btcdAMD64ScanBase, s.regs, s.flags, s.mem, s.fsBase⟩ : State) = s := by
    rw [← enter.run.pc]
  rw [same] at run
  refine arrives_mono run fun t ⟨pc, stack, _, thread, _, low, high, t0, _, kept, link, _⟩ => ?_
  refine ⟨⟨pc, stack, thread, low, high⟩, t0, ?_⟩
  have k0 := Kept.opening (L := scanLayout) (d := 8) enter deep (by decide)
  rw [show s.regs 4 - word scanLayout.frame = n from place] at k0
  rw [frame] at kept
  have k1 := (k0.wrote (rs := [(0, 224), (232, 8)]) (k := 8) (scan_changes kept (by rwa [up]))
    le_rfl scan_places (by
      simp only [Avoid, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      decide) (by decide)).forget (l' := []) nofun
  rw [← show s.regs 4 - word scanLayout.frame = n from place] at k1
  exact Kept.close enter k1 (by change 224 ≤ depth; omega)

end BtcLean.Impl.ISA.X86.WitnessTree
