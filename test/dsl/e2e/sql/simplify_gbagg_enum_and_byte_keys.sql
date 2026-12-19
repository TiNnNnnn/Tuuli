SELECT k, b, addr, words, label, r, m FROM dsl_fd_domain
GROUP BY k, b, addr, words, label, r, m ORDER BY label, k;
