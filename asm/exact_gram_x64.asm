; SPDX-License-Identifier: Apache-2.0
; Copyright (c) 2026 Alexander Stephen Donahue
;
; Exact 128-bit Signed Integer Dot-Product Kernel (x86-64 NASM)
; Used for overflow-free exact Gram matrix verification of MCISQLS(7,11,17,19)
; and quadratic-ring inner product components (MCISQLS(8), MCISQLS(9), POA(5)).
;
; Signature:
;   void exact_dot_i128(const int64_t *a, const int64_t *b, size_t n,
;                       int64_t *out_lo, int64_t *out_hi);
;
; Supports both Microsoft x64 ABI (-DWIN64) and System V AMD64 ABI (Linux/macOS).

default rel
section .text
global exact_dot_i128

exact_dot_i128:
%ifdef WIN64
    ; Windows x64 ABI:
    ;   rcx = a, rdx = b, r8 = n, r9 = out_lo, [rsp + 40] = out_hi
    push    rbx
    push    rsi
    push    rdi
    ; After 3 pushes (24 bytes), stack offset for 5th arg is 40 + 24 = 64
    mov     r11, [rsp + 64]     ; r11 = out_hi
    mov     rsi, rcx            ; rsi = a
    mov     rdi, rdx            ; rdi = b
    mov     rcx, r8             ; rcx = n (loop counter)
    mov     r8,  r9             ; r8  = out_lo
%else
    ; System V AMD64 ABI:
    ;   rdi = a, rsi = b, rdx = n, rcx = out_lo, r8 = out_hi
    push    rbx
    mov     r11, r8             ; r11 = out_hi
    mov     r8,  rcx            ; r8  = out_lo
    mov     rcx, rdx            ; rcx = n (loop counter)
    ; rsi = b, rdi = a (swap names: a*b is commutative!)
%endif
    xor     r9,  r9             ; r9  = acc_lo (64-bit)
    xor     r10, r10            ; r10 = acc_hi (64-bit signed)
    test    rcx, rcx
    jz      .done

.loop:
    mov     rax, [rsi]
    imul    qword [rdi]         ; signed 128-bit product in rdx:rax
    add     r9,  rax
    adc     r10, rdx
    add     rsi, 8
    add     rdi, 8
    dec     rcx
    jnz     .loop

.done:
    mov     [r8],  r9
    mov     [r11], r10
%ifdef WIN64
    pop     rdi
    pop     rsi
    pop     rbx
%else
    pop     rbx
%endif
    ret

%ifndef WIN64
section .note.GNU-stack noalloc noexec nowrite progbits
%endif
